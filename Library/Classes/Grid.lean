/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.Host
public import Library.Classes.Code
public import Library.Classes.Model

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The two hypotheses of the lattice lemma for the capped sums of a system. If the signs of the caps of the system at the columns are read from the codes (`Code`) and the hole cells of different caps of the system are at least two rows apart and inside the box (`Far`), if all further columns are at places 3 or 7 mod 12, then the whole cap family satisfies `Grid`; and two systems with the same places and the same code predicates satisfy `Same`.
The codes of the columns t, t+1 satisfy y < y' <= 2[y/2] + 2, because the integer [y/2] + 1 is a column (`next_code`). So neighbouring cells satisfy `Nb`. Two caps of C0: `sep1`. A cap of the system and a cap of C0: a hole of C0 has y > 2 N1 or z > M1 (`hol_out`), a neighbour of a hole of the system has y <= 2 N1 and z <= M1. Two caps of the system: `Far.sep`.

Notes on the statements. For all N1, M1 and all finite sets S of places.

=== STATEMENTS
* grid_of : If the signs of the caps of a system are read from the codes and the holes of different caps are two rows apart, then all caps together satisfy `Grid`.
* same_of : Two systems with the same places and the same code predicates have the same signs at all cells.
* next_code : The codes of two neighbouring columns
* inner : No hole in the first and the last column and row
-/

/-! # Classes: grid

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith

namespace PT4.Cls

/-- the signs of the caps of the system at the columns with the codes y: hole cells `Hh`, rim cells `Rr` -/
structure Code {ι : Type} (N1 : ℕ) (S : Finset ℕ) (fr : ℤ → ℝ) (C : ι → Ell) (Hh Rr : ι → ℤ → ℤ → Prop) : Prop where
  neg : ∀ i y, Cd N1 S y → ∀ z : ℕ, ((C i).F (vl fr y) z < 0 ↔ Hh i y z)
  zero : ∀ i y, Cd N1 S y → ∀ z : ℕ, ((C i).F (vl fr y) z = 0 ↔ Rr i y z)

/-- the hole cells of the system are inside the box and different caps are two rows apart -/
structure Far {ι : Type} (N1 M1 : ℕ) (Hh : ι → ℤ → ℤ → Prop) : Prop where
  box : ∀ i y z, Hh i y z → 1 ≤ y ∧ y + 2 ≤ 2 * N1 ∧ 1 ≤ z ∧ z + 1 ≤ M1
  sep : ∀ i j y z y' z', Hh i y z → Hh j y' z' → z ≤ z' + 1 → z' ≤ z + 1 → i = j

section

variable {ι : Type} {N1 M1 c : ℕ} {S : Finset ℕ} {fr fr' : ℤ → ℝ} {C C' : ι → Ell} {Hh Rr : ι → ℤ → ℤ → Prop}

theorem cd_box (hS : ∀ p ∈ S, p < N1) {y : ℤ} (h : Cd N1 S y) : 0 ≤ y ∧ y ≤ 2 * (N1 + 100) := by
  rcases h with ⟨m, h1, rfl⟩ | ⟨p, hp, rfl⟩
  · omega
  · have := hS p hp; omega

theorem cd_od (hO : ∀ p ∈ S, p % 12 = 3 ∨ p % 12 = 7) {y : ℤ} (h : Cd N1 S y) : Od y := by
  unfold Od
  rcases h with ⟨m, h1, rfl⟩ | ⟨p, hp, rfl⟩
  · omega
  · have := hO p hp; omega

/-- the codes of two neighbouring columns -/
theorem next_code (h : Fr fr) (hS : ∀ p ∈ S, p < N1) {t : ℕ} (ht : t + 1 < nn N1 (XS S fr)) :
    xi (col N1 (XS S fr) t) < xi (col N1 (XS S fr) (t + 1)) ∧ xi (col N1 (XS S fr) (t + 1)) ≤ 2 * (xi (col N1 (XS S fr) t) / 2) + 2 := by
  have a := code_lt h hS (show t < t + 1 by omega) ht
  refine ⟨a, ?_⟩
  have b := cd_box hS (col_code h hS (t := t) (by omega)).2
  have c := cd_box hS (col_code h hS ht).2
  obtain ⟨s, h1, -, h3⟩ := code_surj h hS (y := 2 * (xi (col N1 (XS S fr) t) / 2) + 2) (Or.inl ⟨((xi (col N1 (XS S fr) t) / 2) + 1).toNat, by omega, by omega⟩)
  rcases Nat.lt_or_ge s (t + 1) with k | k
  · rcases Nat.lt_or_ge s t with k' | k'
    · have := code_lt h hS k' (by omega); omega
    · have e : s = t := by omega
      rw [e] at h3; omega
  · rcases Nat.lt_or_ge (t + 1) s with k' | k'
    · have := code_lt h hS k' h1; omega
    · have e : s = t + 1 := by omega
      rw [e] at h3; omega

theorem first_code (h : Fr fr) (hS : ∀ p ∈ S, p < N1) : xi (col N1 (XS S fr) 0) = 0 := by
  have n0 : 0 < nn N1 (XS S fr) := by simp only [nn]; omega
  have b := cd_box hS (col_code h hS n0).2
  obtain ⟨s, h1, -, h3⟩ := code_surj h hS (y := 0) (Or.inl ⟨0, by omega, by omega⟩)
  rcases Nat.eq_zero_or_pos s with e | e
  · rw [e] at h3; exact h3
  · have := code_lt h hS e h1; omega

theorem rf_of {X : Finset ℝ} {d : Ix0} {x : ℝ} {r : ℕ} (h : (cap0 N1 M1 X d).F x r < 0) : Rf M1 r d := by
  cases d with
  | L1 =>
    simp only [cap0, Ell.F] at h
    have h1 : (r : ℝ) < ((M1 + 53 : ℤ) : ℝ) := by push_cast; nlinarith [sq_nonneg (x - (N1 + 40)), sq_nonneg ((r : ℝ) - (M1 + 45) - 8)]
    have h2 : ((M1 + 37 : ℤ) : ℝ) < (r : ℝ) := by push_cast; nlinarith [sq_nonneg (x - (N1 + 40)), sq_nonneg ((r : ℝ) - (M1 + 45) + 8)]
    have h1' : (r : ℤ) < M1 + 53 := by exact_mod_cast h1
    have h2' : (M1 : ℤ) + 37 < r := by exact_mod_cast h2
    simp only [Rf]; omega
  | L2 =>
    simp only [cap0, Ell.F] at h
    have h1 : (r : ℝ) < ((M1 + 53 : ℤ) : ℝ) := by push_cast; nlinarith [sq_nonneg (x - (N1 + 48)), sq_nonneg ((r : ℝ) - (M1 + 45) - 8)]
    have h2 : ((M1 + 37 : ℤ) : ℝ) < (r : ℝ) := by push_cast; nlinarith [sq_nonneg (x - (N1 + 48)), sq_nonneg ((r : ℝ) - (M1 + 45) + 8)]
    have h1' : (r : ℤ) < M1 + 53 := by exact_mod_cast h1
    have h2' : (M1 : ℤ) + 37 < r := by exact_mod_cast h2
    simp only [Rf]; omega
  | _ => trivial

theorem code_hole (h : Fr fr) (hS : ∀ p ∈ S, p < N1) (K : Code N1 S fr C Hh Rr) {i : ι} {t r : ℕ} (ht : t < nn N1 (XS S fr)) (hh : (C i).F (col N1 (XS S fr) t) r < 0) :
    Hh i (xi (col N1 (XS S fr) t)) r := by
  have a := col_code h hS ht
  rw [a.1] at hh
  exact (K.neg i _ a.2 r).1 hh

/-- no hole in the first and the last column and row -/
theorem inner (h : Fr fr) (hS : ∀ p ∈ S, p < N1) (K : Code N1 S fr C Hh Rr) (Fa : Far N1 M1 Hh) (κ : Kap ι N1 M1 (XS S fr)) {t r : ℕ} (ht : t < nn N1 (XS S fr))
    (hh : (EE N1 M1 (XS S fr).card (XS S fr) C κ).F (col N1 (XS S fr) t) r < 0) : 1 ≤ t ∧ t + 1 < nn N1 (XS S fr) ∧ 1 ≤ r ∧ r + 1 < mm M1 := by
  have hg := good_XS h hS
  have ce := cell hg ht
  have f0 := first_code h hS
  have f1 : t = 0 → xi (col N1 (XS S fr) t) = 0 := fun e => by rw [e]; exact f0
  simp only [nn, mm] at ht ⊢
  rcases κ with i | d
  · have b := Fa.box i _ _ (code_hole h hS K (by simpa only [nn] using ht) hh)
    unfold Cl at ce
    have : t ≠ 0 := fun e => by have := f1 e; omega
    omega
  · have b := bord ce (fun e => by rw [f1 (by omega)]) ((c0_signs hg d.2 (by simpa only [nn] using ht) r).1 hh) d.2
    omega

theorem grid_of (h : Fr fr) (hS : ∀ p ∈ S, p < N1) (hO : ∀ p ∈ S, p % 12 = 3 ∨ p % 12 = 7) (hA : Sys0 N1 M1 (XS S fr) C) (K : Code N1 S fr C Hh Rr) (Fa : Far N1 M1 Hh) (hc : (XS S fr).card = c) :
    Grid (N1 + c + 100 + 1) (mm M1) (col N1 (XS S fr)) (fun k => (k : ℝ)) (EE N1 M1 c (XS S fr) C) := by
  subst hc
  have hg := good_XS h hS
  refine { hn := by omega, hm := by simp only [mm]; omega, hf := fun a b k k' => col_mono hg k k', hg := fun a b k _ => Nat.cast_lt.2 k, pos := fun κ => by rw [EE_cap]; exact cap_pos hA κ, nb0 := ?_, nb := ?_, bdA := ?_, bdB := ?_ }
  · intro κ κ' ne t r ht hr hh
    by_contra k
    rw [EE_cap] at hh k
    exact ne (disj hA κ κ' ht r hh (not_lt.1 k))
  · intro κ κ' ne t t' r r' ht ht' hr hr' a1 a2 b1 b2 e hh
    by_contra k
    rw [not_le] at k
    apply ne
    have nbr : Nb t (xi (col N1 (XS S fr) t)) r t' (xi (col N1 (XS S fr) t')) r' := by
      unfold Nb
      by_cases tt : t = t'
      · left; rw [tt]; omega
      · have e' : r = r' := e.resolve_left tt
        rcases Nat.lt_or_ge t t' with q | q
        · right; left
          have s : t' = t + 1 := by omega
          subst s
          have := next_code h hS ht'
          omega
        · right; right
          have s : t = t' + 1 := by omega
          subst s
          have := next_code h hS ht
          omega
    have ce := cell hg ht
    have ce' := cell hg ht'
    have od := cd_od hO (col_code h hS ht).2
    have od' := cd_od hO (col_code h hS ht').2
    rcases κ with i | d <;> rcases κ' with j | d'
    · exact congrArg Sum.inl (Fa.sep i j _ _ _ _ (code_hole h hS K ht hh) (code_hole h hS K ht' k) (by omega) (by omega))
    · exfalso
      have b := Fa.box i _ _ (code_hole h hS K ht hh)
      have o := hol_out ce' ((c0_signs hg d'.2 ht' r').1 k)
      unfold Nb at nbr; omega
    · exfalso
      have b := Fa.box j _ _ (code_hole h hS K ht' k)
      have o := hol_out ce ((c0_signs hg d.2 ht r).1 hh)
      unfold Nb at nbr; omega
    · exact congrArg Sum.inr (Subtype.ext (sep1 ce ce' od od' nbr ((c0_signs hg d.2 ht r).1 hh) (rf_of hh) ((c0_signs hg d'.2 ht' r').1 k) (rf_of k)))
  · intro κ r hr
    refine ⟨not_lt.1 fun k => ?_, not_lt.1 fun k => ?_⟩
    · have := inner h hS K Fa κ (t := 0) (by simp only [nn]; omega) k; omega
    · have := inner h hS K Fa κ (t := N1 + (XS S fr).card + 100 + 1 - 1) (by simp only [nn]; omega) k; simp only [nn] at this; omega
  · intro κ t ht
    refine ⟨not_lt.1 fun k => ?_, not_lt.1 fun k => ?_⟩
    · have := inner h hS K Fa κ (r := 0) ht k; omega
    · have := inner h hS K Fa κ (r := mm M1 - 1) ht k; omega

theorem same_of (h : Fr fr) (h' : Fr fr') (hS : ∀ p ∈ S, p < N1) (K : Code N1 S fr C Hh Rr) (K' : Code N1 S fr' C' Hh Rr) (hc : (XS S fr).card = c) (hc' : (XS S fr').card = c) :
    Same (N1 + c + 100 + 1) (mm M1) (col N1 (XS S fr)) (fun k => (k : ℝ)) (col N1 (XS S fr')) (fun k => (k : ℝ)) (EE N1 M1 c (XS S fr) C) (EE N1 M1 c (XS S fr') C') := by
  intro κ t r ht hr
  have n1 : c = S.card := by rw [← hc, card_XS h]
  have e := cd_eq h h' hS (t := t) (by omega)
  have t1 : t < nn N1 (XS S fr) := by simp only [nn, hc]; exact ht
  have t2 : t < nn N1 (XS S fr') := by simp only [nn, hc']; exact ht
  rcases κ with i | d
  · show ((C i).F (col N1 (XS S fr) t) r < 0 ↔ (C' i).F (col N1 (XS S fr') t) r < 0) ∧ ((C i).F (col N1 (XS S fr) t) r = 0 ↔ (C' i).F (col N1 (XS S fr') t) r = 0)
    have a := col_code h hS t1
    have a' := col_code h' hS t2
    rw [← e] at a'
    have f1 : (C i).F (col N1 (XS S fr) t) r = (C i).F (vl fr (xi (col N1 (XS S fr) t))) r := by rw [← a.1]
    have f2 : (C' i).F (col N1 (XS S fr') t) r = (C' i).F (vl fr' (xi (col N1 (XS S fr) t))) r := by rw [← a'.1]
    rw [f1, f2]
    exact ⟨(K.neg i _ a.2 r).trans (K'.neg i _ a.2 r).symm, (K.zero i _ a.2 r).trans (K'.zero i _ a.2 r).symm⟩
  · exact c0_same (good_XS h hS) (good_XS h' hS) (by rw [hc, hc']) t1 e (by rw [hc]; exact d.2) r

end

end PT4.Cls
