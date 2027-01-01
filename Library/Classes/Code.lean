/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.Layout

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Columns given by places. A finite set S of places p and numbers 0 < fr p < 1 give the further columns p + fr p, one in each interval (p,p+1), p in S. The number xi of the column number t depends on S only, and so do the signs of all caps of C0 at all cells.
vl(2m) = m, vl(2m+1) = m + fr m is a strictly increasing function on the integers, and xi(vl y) = y. The columns are the values vl y at the codes y = 2m, m <= N1+100, and y = 2p+1, p in S. The map t -> xi(column t) is the increasing enumeration of this set of codes, so it does not depend on fr. Signs: a cap of a row or a level cap is > 0 at x < N1, and the columns x >= N1 are the same integers. The caps D(i,j), X(i,j) are at an integer row <= 0 or < 0 exactly on an interval of x with integer ends, so this is read from xi(x). A domino cap of the column number u is < 0 only at the number u, 0 at the numbers u-1, u+1 or two rows further, and > 0 at the other cells.

Notes on the statements. For all N1, M1, all S below N1 and all fr with values in (0,1). `cd_eq` and `c0_same` compare two functions fr, fr' with the same S.

=== STATEMENTS
* vl, XS, Cd : Further columns p + fr p, one in each interval (p,p+1), p in a finite set S.
* cd_eq : The code of the column number t (2m for the integer m, 2p+1 for the column in (p,p+1)) depends on S only, not on fr.
* c0_same : So do the signs of all host caps at all cells.
* code_surj : Each code is the code of a column
* iD : The caps D: signs from the code
* iX : The caps X: signs from the code
* iC : The domino caps of the columns: signs from the numbers
-/

/-! # Classes: code

An extract: this file holds only the declarations that the theorems of this repository use. -/

open PT4.Red PT4.Arith

namespace PT4.Cls

/-! ## 1. Codes -/
/-- the column with the code y -/
noncomputable def vl (fr : ℤ → ℝ) (y : ℤ) : ℝ := ((y / 2 : ℤ) : ℝ) + ((y % 2 : ℤ) : ℝ) * fr (y / 2)

/-- numbers strictly between 0 and 1 -/
def Fr (fr : ℤ → ℝ) : Prop := ∀ p, 0 < fr p ∧ fr p < 1

variable {fr fr' : ℤ → ℝ}

theorem vl_even (fr : ℤ → ℝ) (m : ℤ) : vl fr (2 * m) = m := by
  unfold vl
  rw [show 2 * m / 2 = m by omega, show 2 * m % 2 = 0 by omega]; simp

theorem vl_odd (fr : ℤ → ℝ) (m : ℤ) : vl fr (2 * m + 1) = m + fr m := by
  unfold vl
  rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1) % 2 = 1 by omega]; simp

theorem vl_mono (h : Fr fr) : StrictMono (vl fr) := by
  apply strictMono_int_of_lt_succ
  intro y
  rcases Int.emod_two_eq_zero_or_one y with k | k
  · obtain ⟨m, rfl⟩ : ∃ m, y = 2 * m := ⟨y / 2, by omega⟩
    rw [vl_even, vl_odd]; linarith [(h m).1]
  · obtain ⟨m, rfl⟩ : ∃ m, y = 2 * m + 1 := ⟨y / 2, by omega⟩
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, vl_even, vl_odd]; push_cast; linarith [(h m).2]

theorem xi_vl (h : Fr fr) (y : ℤ) : xi (vl fr y) = y := by
  rcases Int.emod_two_eq_zero_or_one y with k | k
  · obtain ⟨m, rfl⟩ : ∃ m, y = 2 * m := ⟨y / 2, by omega⟩
    rw [vl_even, xi_int]
  · obtain ⟨m, rfl⟩ : ∃ m, y = 2 * m + 1 := ⟨y / 2, by omega⟩
    rw [vl_odd]
    have a := (h m).1
    have b := (h m).2
    have c := (lt_iff_xi ((m : ℝ) + fr m) (m + 1)).1 (by push_cast; linarith)
    have d : ¬ xi ((m : ℝ) + fr m) ≤ 2 * m := fun e => by have := (le_iff_xi _ _).2 e; linarith
    omega

/-- the further columns -/
noncomputable def XS (S : Finset ℕ) (fr : ℤ → ℝ) : Finset ℝ := S.image fun p : ℕ => vl fr (2 * (p : ℤ) + 1)

theorem card_XS (h : Fr fr) (S : Finset ℕ) : (XS S fr).card = S.card :=
  Finset.card_image_of_injective _ fun a b e => by have := (vl_mono h).injective e; omega

theorem mem_XS {S : Finset ℕ} {x : ℝ} : x ∈ XS S fr ↔ ∃ p ∈ S, x = vl fr (2 * (p : ℤ) + 1) := by
  simp only [XS, Finset.mem_image]
  exact ⟨fun ⟨p, a, b⟩ => ⟨p, a, b.symm⟩, fun ⟨p, a, b⟩ => ⟨p, a, b.symm⟩⟩

theorem good_XS (h : Fr fr) {S : Finset ℕ} {N1 : ℕ} (hS : ∀ p ∈ S, p < N1) : Good N1 (XS S fr) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_XS.1 hx
  rw [vl_odd]
  have a := (h p).1
  have b := (h p).2
  have c : ((p : ℤ) : ℝ) + 1 ≤ N1 := by exact_mod_cast hS p hp
  have d : (0 : ℝ) ≤ ((p : ℤ) : ℝ) := by exact_mod_cast Int.natCast_nonneg p
  refine ⟨by linarith, by linarith, fun k e => ?_⟩
  have e1 : ((p : ℤ) : ℝ) < k := by linarith
  have e2 : (k : ℝ) < ((p + 1 : ℤ) : ℝ) := by push_cast; push_cast at e; linarith
  have e3 : (p : ℤ) < k := by exact_mod_cast e1
  have e4 : k < (p : ℤ) + 1 := by exact_mod_cast e2
  omega

/-- the codes of the columns -/
def Cd (N1 : ℕ) (S : Finset ℕ) (y : ℤ) : Prop := (∃ m : ℕ, m ≤ N1 + 100 ∧ y = 2 * m) ∨ ∃ p ∈ S, y = 2 * (p : ℤ) + 1

section

variable {N1 : ℕ} {S : Finset ℕ}

theorem cols_iff (N : ℕ) (y : ℤ) (h : Fr fr) : vl fr y ∈ Cols N (XS S fr) ↔ (∃ m : ℕ, m ≤ N ∧ y = 2 * m) ∨ ∃ p ∈ S, y = 2 * (p : ℤ) + 1 := by
  constructor
  · rintro (k | ⟨m, k1, k2⟩)
    · obtain ⟨p, hp, e⟩ := mem_XS.1 k
      exact Or.inr ⟨p, hp, (vl_mono h).injective e⟩
    · left; refine ⟨m, k1, (vl_mono h).injective ?_⟩
      rw [k2, vl_even]; simp
  · rintro (⟨m, k1, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact Or.inr ⟨m, k1, by rw [vl_even]; simp⟩
    · exact Or.inl (mem_XS.2 ⟨p, hp, rfl⟩)

theorem cols_code (N : ℕ) (h : Fr fr) {x : ℝ} (hx : x ∈ Cols N (XS S fr)) : x = vl fr (xi x) := by
  rcases hx with k | ⟨m, -, rfl⟩
  · obtain ⟨p, -, rfl⟩ := mem_XS.1 k; rw [xi_vl h]
  · have e : ((m : ℕ) : ℝ) = vl fr (2 * (m : ℤ)) := by rw [vl_even]; simp
    rw [e, xi_vl h]

theorem col_code (h : Fr fr) (hS : ∀ p ∈ S, p < N1) {t : ℕ} (ht : t < nn N1 (XS S fr)) :
    col N1 (XS S fr) t = vl fr (xi (col N1 (XS S fr) t)) ∧ Cd N1 S (xi (col N1 (XS S fr) t)) := by
  have m := col_mem (good_XS h hS) ht
  have e := cols_code _ h m
  refine ⟨e, ?_⟩
  rw [e] at m
  exact (cols_iff _ _ h).1 m

theorem code_lt (h : Fr fr) (hS : ∀ p ∈ S, p < N1) {t t' : ℕ} (a : t < t') (ht : t' < nn N1 (XS S fr)) : xi (col N1 (XS S fr) t) < xi (col N1 (XS S fr) t') := by
  have := col_mono (good_XS h hS) a ht
  rw [(col_code h hS (a.trans ht)).1, (col_code h hS ht).1] at this
  exact (vl_mono h).lt_iff_lt.1 this

/-- each code is the code of a column -/
theorem code_surj (h : Fr fr) (hS : ∀ p ∈ S, p < N1) {y : ℤ} (hy : Cd N1 S y) : ∃ t, t < nn N1 (XS S fr) ∧ col N1 (XS S fr) t = vl fr y ∧ xi (col N1 (XS S fr) t) = y := by
  obtain ⟨t, a, b⟩ := col_surj (good_XS h hS) ((cols_iff (N1 + 100) y h).2 hy)
  exact ⟨t, a, b, by rw [b, xi_vl h]⟩

/-- the codes do not depend on the numbers fr -/
theorem cd_eq (h : Fr fr) (h' : Fr fr') (hS : ∀ p ∈ S, p < N1) {t : ℕ} (ht : t < N1 + S.card + 100 + 1) : xi (col N1 (XS S fr) t) = xi (col N1 (XS S fr') t) := by
  have n1 : nn N1 (XS S fr) = N1 + S.card + 100 + 1 := by simp only [nn, card_XS h]
  have n2 : nn N1 (XS S fr') = N1 + S.card + 100 + 1 := by simp only [nn, card_XS h']
  have m1 : StrictMono fun i : Fin (N1 + S.card + 100 + 1) => xi (col N1 (XS S fr) i) := fun a b k => code_lt h hS k (by rw [n1]; exact b.2)
  have m2 : StrictMono fun i : Fin (N1 + S.card + 100 + 1) => xi (col N1 (XS S fr') i) := fun a b k => code_lt h' hS k (by rw [n2]; exact b.2)
  have r : Set.range (fun i : Fin (N1 + S.card + 100 + 1) => xi (col N1 (XS S fr) i)) = Set.range fun i : Fin (N1 + S.card + 100 + 1) => xi (col N1 (XS S fr') i) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨s, a, -, c⟩ := code_surj h' hS (col_code h hS (t := i) (by rw [n1]; exact i.2)).2
      exact ⟨⟨s, by rw [← n2]; exact a⟩, c⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨s, a, -, c⟩ := code_surj h hS (col_code h' hS (t := i) (by rw [n2]; exact i.2)).2
      exact ⟨⟨s, by rw [← n1]; exact a⟩, c⟩
  exact congrFun ((StrictMono.range_inj_of_wellFoundedLT m1 m2).1 r) ⟨t, ht⟩

end

/-! ## 2. The signs of C0 -/
theorem gt_iff_xi (x : ℝ) (i : ℤ) : (i : ℝ) < x ↔ 2 * i < xi x := by rw [← not_le, ← not_le, le_iff_xi]

theorem ge_iff_xi (x : ℝ) (i : ℤ) : (i : ℝ) ≤ x ↔ 2 * i ≤ xi x := by rw [← not_lt, ← not_lt, lt_iff_xi]

/-- the sign of (x-a)(x-b) -/
theorem prod_sign {x a b : ℝ} (h : a < b) : ((x - a) * (x - b) < 0 ↔ a < x ∧ x < b) ∧ ((x - a) * (x - b) ≤ 0 ↔ a ≤ x ∧ x ≤ b) := by
  constructor
  · constructor
    · intro k
      rcases mul_neg_iff.1 k with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    · rintro ⟨k1, k2⟩; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · constructor
    · intro k
      rcases mul_nonpos_iff.1 k with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    · rintro ⟨k1, k2⟩; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- the caps D: signs from the code -/
theorem iD (x : ℝ) (i j z : ℤ) : ((eD i j).F x z < 0 ↔ hD i j (xi x) z) ∧ ((eD i j).F x z ≤ 0 ↔ nD i j (xi x) z) := by
  refine ⟨⟨(sD x i j z).1, ?_⟩, ⟨(sD x i j z).2, ?_⟩⟩
  all_goals
    have e : (eD i j).F x z = (x - i) * (x - i - 1) / 2 + ((z - j : ℤ) : ℝ) ^ 2 - 1 := by simp only [eD, Ell.F]; push_cast; ring
    rw [e]
  · rintro (⟨rfl, h1, h2⟩ | ⟨h, h1, h2⟩)
    · have a := (gt_iff_xi x (i - 1)).2 (by omega)
      have b := (lt_iff_xi x (i + 2)).2 (by omega)
      push_cast at a b
      rw [sub_self]; push_cast; nlinarith
    · have a := (gt_iff_xi x i).2 (by omega)
      have b := (lt_iff_xi x (i + 1)).2 (by omega)
      push_cast at b
      have h3 : ((z - j : ℤ) : ℝ) ^ 2 = 1 := by rcases h with h | h <;> rw [h] <;> push_cast <;> ring
      rw [h3]; nlinarith
  · rintro (⟨rfl, h1, h2⟩ | ⟨h, h1, h2⟩)
    · have a := (ge_iff_xi x (i - 1)).2 (by omega)
      have b := (le_iff_xi x (i + 2)).2 (by omega)
      push_cast at a b
      rw [sub_self]; push_cast; nlinarith
    · have a := (ge_iff_xi x i).2 (by omega)
      have b := (le_iff_xi x (i + 1)).2 (by omega)
      push_cast at b
      have h3 : ((z - j : ℤ) : ℝ) ^ 2 = 1 := by rcases h with h | h <;> rw [h] <;> push_cast <;> ring
      rw [h3]; nlinarith

/-- the caps X: signs from the code -/
theorem iX (x : ℝ) (i j z : ℤ) : ((eX i j).F x z < 0 ↔ hX i j (xi x) z) ∧ ((eX i j).F x z ≤ 0 ↔ nX i j (xi x) z) := by
  refine ⟨⟨(sX x i j z).1, ?_⟩, ⟨(sX x i j z).2, ?_⟩⟩
  all_goals
    have e : (eX i j).F x z = ((x - i) ^ 2 - 1) / 3 + ((z - j : ℤ) : ℝ) ^ 2 - 1 := by simp only [eX, Ell.F]; push_cast; ring
    rw [e]
  · rintro (⟨rfl, h1, h2⟩ | ⟨h, h1, h2⟩)
    · have a := (gt_iff_xi x (i - 2)).2 (by omega)
      have b := (lt_iff_xi x (i + 2)).2 (by omega)
      push_cast at a b
      rw [sub_self]; push_cast; nlinarith
    · have a := (gt_iff_xi x (i - 1)).2 (by omega)
      have b := (lt_iff_xi x (i + 1)).2 (by omega)
      push_cast at a b
      have h3 : ((z - j : ℤ) : ℝ) ^ 2 = 1 := by rcases h with h | h <;> rw [h] <;> push_cast <;> ring
      rw [h3]; nlinarith
  · rintro (⟨rfl, h1, h2⟩ | ⟨h, h1, h2⟩)
    · have a := (ge_iff_xi x (i - 2)).2 (by omega)
      have b := (le_iff_xi x (i + 2)).2 (by omega)
      push_cast at a b
      rw [sub_self]; push_cast; nlinarith
    · have a := (ge_iff_xi x (i - 1)).2 (by omega)
      have b := (le_iff_xi x (i + 1)).2 (by omega)
      push_cast at a b
      have h3 : ((z - j : ℤ) : ℝ) ^ 2 = 1 := by rcases h with h | h <;> rw [h] <;> push_cast <;> ring
      rw [h3]; nlinarith

/-- the domino caps of the columns: signs from the numbers -/
theorem iC {f : ℕ → ℝ} {n : ℕ} (hf : ∀ a b, a < b → b < n → f a < f b) {u : ℕ} (hu : 1 ≤ u) (hu' : u + 1 < n) {t : ℕ} (ht : t < n) (j z : ℤ) :
    ((eC (f (u - 1)) (f u) (f (u + 1)) j).F (f t) z < 0 ↔ hC u j t z) ∧ ((eC (f (u - 1)) (f u) (f (u + 1)) j).F (f t) z ≤ 0 ↔ nC u j t z) := by
  have a := hf (u - 1) u (by omega) (by omega)
  have b := hf u (u + 1) (by omega) hu'
  have hp : 0 < (f u - f (u - 1)) * (f (u + 1) - f u) := mul_pos (by linarith) (by linarith)
  have e : (eC (f (u - 1)) (f u) (f (u + 1)) j).F (f t) z =
      (f t - f (u - 1)) * (f t - f (u + 1)) / ((f u - f (u - 1)) * (f (u + 1) - f u)) + ((z - j : ℤ) : ℝ) * (((z - j : ℤ) : ℝ) - 1) / 2 := by
    rw [eC_F a b]; push_cast; ring
  have mid : (f u - f (u - 1)) * (f u - f (u + 1)) / ((f u - f (u - 1)) * (f (u + 1) - f u)) = -1 := by rw [div_eq_iff hp.ne']; ring
  refine ⟨⟨(sC hf hu hu' ht j z).1, ?_⟩, ⟨(sC hf hu hu' ht j z).2, ?_⟩⟩ <;> rw [e]
  · rintro ⟨h1, h2⟩
    have h1' : t = u := by exact_mod_cast h1
    subst h1'
    rw [mid]
    rcases h2 with h | h <;> rw [h] <;> push_cast <;> norm_num
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · have h1' : t = u := by exact_mod_cast h1
      subst h1'
      rw [mid]
      have h4 : z - j = -1 ∨ z - j = 0 ∨ z - j = 1 ∨ z - j = 2 := by omega
      rcases h4 with h | h | h | h <;> rw [h] <;> norm_num
    · have h0 : (f t - f (u - 1)) * (f t - f (u + 1)) = 0 := by
        rcases h1 with h | h
        · have : t = u + 1 := by omega
          rw [this]; ring
        · have : t = u - 1 := by omega
          rw [this]; ring
      rw [h0]
      rcases h2 with h | h <;> rw [h] <;> push_cast <;> norm_num

/-- THE SIGNS OF C0 depend on the codes only -/
theorem c0_same {N1 M1 : ℕ} {X X' : Finset ℝ} (hg : Good N1 X) (hg' : Good N1 X') (hk : X'.card = X.card) {t : ℕ} (ht : t < nn N1 X) (hx : xi (col N1 X t) = xi (col N1 X' t))
    {c : Ix0} (hc : c.Ok N1 M1 X.card) (r : ℕ) :
    ((cap0 N1 M1 X c).F (col N1 X t) r < 0 ↔ (cap0 N1 M1 X' c).F (col N1 X' t) r < 0) ∧ ((cap0 N1 M1 X c).F (col N1 X t) r = 0 ↔ (cap0 N1 M1 X' c).F (col N1 X' t) r = 0) := by
  have ht' : t < nn N1 X' := by simp only [nn, hk]; exact ht
  -- it is enough to compare < 0 and <= 0
  have red : ∀ {a b : ℝ}, (a < 0 ↔ b < 0) → (a ≤ 0 ↔ b ≤ 0) → (a < 0 ↔ b < 0) ∧ (a = 0 ↔ b = 0) := by
    intro a b h1 h2
    exact ⟨h1, fun e => le_antisymm (h2.1 e.le) (not_lt.1 fun k => absurd (h1.2 k) (by rw [e]; exact lt_irrefl 0)),
      fun e => le_antisymm (h2.2 e.le) (not_lt.1 fun k => absurd (h1.1 k) (by rw [e]; exact lt_irrefl 0))⟩
  -- caps that do not depend on X and are positive at x < N1
  have far : ∀ w : Ell, (∀ x : ℝ, xi x < 2 * N1 → (x = col N1 X t ∨ x = col N1 X' t) → 0 < w.F x r) → (w.F (col N1 X t) r < 0 ↔ w.F (col N1 X' t) r < 0) ∧ (w.F (col N1 X t) r = 0 ↔ w.F (col N1 X' t) r = 0) := by
    intro w hw
    rcases col_cases hg ht with ⟨-, a⟩ | ⟨a, -, b⟩
    · have p := hw _ a (Or.inl rfl)
      have p' := hw _ (by rw [← hx]; exact a) (Or.inr rfl)
      exact ⟨⟨fun k => absurd k (not_lt.2 p.le), fun k => absurd k (not_lt.2 p'.le)⟩, ⟨fun k => absurd k p.ne', fun k => absurd k p'.ne'⟩⟩
    · rcases col_cases hg' ht' with ⟨a', -⟩ | ⟨-, -, b'⟩
      · omega
      · rw [b, b', hk]; exact ⟨Iff.rfl, Iff.rfl⟩
  have pos : ∀ d : Ix0, d.Ok N1 M1 X.card → grp d ≠ 1 → ∀ x : ℝ, xi x < 2 * N1 → (x = col N1 X t ∨ x = col N1 X' t) → (cap0 N1 M1 X' d) = cap0 N1 M1 X d → 0 < (cap0 N1 M1 X d).F x r := by
    intro d hd gd x hxx hx2 same
    by_contra k
    have key : ∀ {k' : ℕ} {t' y z : ℤ}, Cl N1 k' t' y → Non N1 M1 k' t' y z d → y < 2 * N1 → False := by
      intro k' t' y z h1 h2 h3
      have z1 := zone h1 (non_pl h1 h2)
      have g : grp d = 0 ∨ grp d = 1 ∨ grp d = 2 := by cases d <;> simp [grp]
      rcases g with g | g | g
      · rw [g] at z1; simp only [Zo] at z1; omega
      · exact gd g
      · rw [g] at z1; simp only [Zo] at z1; omega
    rcases hx2 with e | e
    · rw [e] at k hxx
      exact key (cell hg ht) ((c0_signs hg hd ht r).2 (not_lt.1 k)) hxx
    · rw [← same, e] at k
      rw [e] at hxx
      exact key (cell hg' ht') ((c0_signs hg' (by rw [hk]; exact hd) ht' r).2 (not_lt.1 k)) hxx
  cases c with
  | rdom j s => exact far _ fun x a b => pos (.rdom j s) hc (by simp [grp]) x a b rfl
  | rD j => exact far _ fun x a b => pos (.rD j) hc (by simp [grp]) x a b rfl
  | rX j => exact far _ fun x a b => pos (.rX j) hc (by simp [grp]) x a b rfl
  | cdom u s =>
    simp only [Ix0.Ok] at hc
    have A := iC (f := col N1 X) (n := nn N1 X) (fun a b h h' => col_mono hg h h') hc.1 (by simp only [nn]; omega) ht ((PC (N1 + X.card) M1 u + 1 + 4 * (s : ℕ) + 2 * (u % 2) : ℕ) : ℤ) r
    have B := iC (f := col N1 X') (n := nn N1 X') (fun a b h h' => col_mono hg' h h') hc.1 (by simp only [nn, hk]; omega) ht' ((PC (N1 + X.card) M1 u + 1 + 4 * (s : ℕ) + 2 * (u % 2) : ℕ) : ℤ) r
    simp only [Int.cast_natCast] at A B
    have R := red (A.1.trans B.1.symm) (A.2.trans B.2.symm)
    simp only [cap0, hk]; exact R
  | cD i =>
    have A := iD (col N1 X t) i ((PC N1 M1 i + 15 + 3 * (i % 3) : ℕ) : ℤ) r
    have B := iD (col N1 X' t) i ((PC N1 M1 i + 15 + 3 * (i % 3) : ℕ) : ℤ) r
    rw [← hx] at B
    simp only [Int.cast_natCast] at A B
    exact red (A.1.trans B.1.symm) (A.2.trans B.2.symm)
  | cX i =>
    have A := iX (col N1 X t) i ((PC N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℤ) r
    have B := iX (col N1 X' t) i ((PC N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℤ) r
    rw [← hx] at B
    simp only [Int.cast_natCast] at A B
    exact red (A.1.trans B.1.symm) (A.2.trans B.2.symm)
  | L1 => exact far _ fun x a b => pos .L1 trivial (by simp [grp]) x a b rfl
  | L2 => exact far _ fun x a b => pos .L2 trivial (by simp [grp]) x a b rfl
  | L3 => exact far _ fun x a b => pos .L3 trivial (by simp [grp]) x a b rfl

end PT4.Cls
