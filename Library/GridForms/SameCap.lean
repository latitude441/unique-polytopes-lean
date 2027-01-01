/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LinkedCaps.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 3.2 (and the holes of Lemma 3.1), "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

OBJECTS. The cells, the forms phi and the five kinds of caps are those of Section 3 of the paper: phi_(t,r)(y, z) = 1 - a_t . y - a_r . z, and the caps D, D', X, X', O at a cell. CapSet S contains the caps at the cells (i, j) with i - 5j = 19 or 22 (kind D), 16 or 31 (kind D'), 0 (kind X), 8 (kind X'), and the caps O at the cells of S. Allowed S: for each (i,j) in S, i - 5j is the class of an odd number from 37 to n - 11.

phi_neg_iff. The library also has a cap as a vector of R^5; this vector is a positive multiple of (1, point of the cap) (cap_pt). The sign lemma cap_sign says that the form of a cell at this vector is negative on the listed hole, 0 on the listed rim and positive elsewhere. So phi is negative exactly on the hole.

capSet_iff. A name of a cap is either a pair (family, row j), with six families, or an element of S. The cell of the name (family with residue rho, j) is (5j + rho, j), so its class i - 5j is rho. Conversely a cell (i, j) with class rho is the cell of the name with row j.

lemma_3_2. Give each cell (t, r) the class t - 5r modulo n. A hole cell of a cap with class rho has a class rho + e, where e is one of a few small integers that depend on the kind: a step in the first coordinate changes the class by 1 and a step in the second by 5. For two of the six families, a finite table (same_cap_index and tab_adj) lists all hole cells and all equal or adjacent pairs; the classes are small integers, so equality modulo n >= 42 is equality of integers, and the table shows that the families and rows are equal. A cap O has one hole cell, with class between 37 and n - 11, and this is not equal or adjacent to a hole class of the six families. For two caps O with adjacent holes the classes would differ by 1, -1, 5 or -5, but both are odd numbers in a range where no reduction modulo n occurs, so this is impossible; so the holes are the same cell and the caps are equal.

=== STATEMENTS
* phi_neg_iff : Let n >= 7, k one of the five kinds of caps, c a cell and s a cell. Then phi_s is negative at the point of the cap of kind k at c if and only if s is in the listed hole of this cap.
  Reader verdict: FAITHFUL
* capSet_iff : For a finite set S of cells (no condition on S) and a point w of R^4: w is in CapSet S if and only if w is the point of some cap name, that is, of a pair (one of the six fixed families, row) or of an element of S.
  Reader verdict: FAITHFUL
* lemma_3_2 : Let n >= 42 be prime to 5 (the last condition is not used), S an Allowed finite set of cells, w and w' points of CapSet S, and s, s' cells that are equal or adjacent (one coordinate is equal and the other differs by 1 or -1 modulo n). If phi_s(w) < 0 and phi_s'(w') < 0, then w = w'.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4.PapForm

open PT4.Cap (Cl E5 Kind T T_apply cap shift InHole InBd cap_sign)

open PT4.Lnk PT4.Lnk.Res

open PT4.Cap.Comb (eq_of_cast O_hole shift_inj)

/-- two cells are adjacent: they differ by +1 or -1 in exactly one coordinate -/
def Adj {n : ℕ} (s s' : Cl n) : Prop :=
  (s.2 = s'.2 ∧ (s'.1 = s.1 + 1 ∨ s'.1 = s.1 - 1)) ∨ (s.1 = s'.1 ∧ (s'.2 = s.2 + 1 ∨ s'.2 = s.2 - 1))

/-- (3.1): the affine function of the cell (t,r) at the point w = (y,z) -/
noncomputable def phi {n : ℕ} (s : Cl n) (w : Fin 4 → ℝ) : ℝ := 1 - a s.1 ⬝ᵥ ![w 0, w 1] - a s.2 ⬝ᵥ ![w 2, w 3]

/-- the set C of caps (Table 3.2) -/
def CapSet {n : ℕ} (S : Finset (Cl n)) : Set (Fin 4 → ℝ) :=
  {w | ∃ i j : ZMod n, (i - 5 * j = 0 ∧ w = capPt .X (i, j)) ∨ (i - 5 * j = 8 ∧ w = capPt .X' (i, j)) ∨
    ((i - 5 * j = 19 ∨ i - 5 * j = 22) ∧ w = capPt .D (i, j)) ∨ ((i - 5 * j = 16 ∨ i - 5 * j = 31) ∧ w = capPt .D' (i, j)) ∨
    ((i, j) ∈ S ∧ w = capPt .O (i, j))}

section

variable {n : ℕ} {κ : Type}

/-- the five steps from a cell to an equal or adjacent cell -/
def steps : List (ℤ × ℤ) := [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]

theorem tab_adj : ∀ d ∈ steps, ∀ i : Fin 6, ∀ e ∈ (fam i).1.hole, ∀ i' : Fin 6, ∀ e' ∈ (fam i').1.hole, fc i + rc e + rc d = fc i' + rc e' →
    i = i' ∧ e' = (e.1 + d.1, e.2 + d.2) := by decide +kernel

theorem rng_steps : ∀ d ∈ steps, -5 ≤ rc d ∧ rc d ≤ 5 ∧ (d = (0, 0) ∨ rc d % 2 = 1) := by decide +kernel

theorem step_of {s s' : Cl n} (h : s = s' ∨ Adj s s') : ∃ d ∈ steps, s' = shift s d := by
  obtain ⟨t, r⟩ := s
  obtain ⟨t', r'⟩ := s'
  rcases h with h | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact ⟨(0, 0), by simp [steps], by rw [← h]; simp [shift]⟩
  · exact ⟨(1, 0), by simp [steps], by simp only at h1 h2; subst h1 h2; simp [shift]⟩
  · exact ⟨(-1, 0), by simp [steps], by simp only at h1 h2; subst h1 h2; simp [shift, sub_eq_add_neg]⟩
  · exact ⟨(0, 1), by simp [steps], by simp only at h1 h2; subst h1 h2; simp [shift]⟩
  · exact ⟨(0, -1), by simp [steps], by simp only at h1 h2; subst h1 h2; simp [shift, sub_eq_add_neg]⟩

/-- Lemma 3.2 with the names of the caps and the table of the holes -/
theorem same_cap_index (hn : 42 ≤ n) (z : κ → Cl n) (hz : Good z) (c c' : Cp n κ) {s s' : Cl n} (hs : s = s' ∨ Adj s s')
    (h : InHole (kd c) (ce z c) s) (h' : InHole (kd c') (ce z c') s') : c = c' := by
  have hn' : (42 : ℤ) ≤ n := by exact_mod_cast hn
  obtain ⟨d, hd, hd'⟩ := step_of hs
  obtain ⟨d1, d2, d3⟩ := rng_steps d hd
  obtain ⟨e, he, hs⟩ := h
  obtain ⟨e', he', hs'⟩ := h'
  have hq : shift (shift (ce z c) e) d = shift (ce z c') e' := by rw [← hs, ← hs', hd']
  have hc := congrArg cls hq
  rw [cls_shift] at hc
  rcases c with ⟨i, j⟩ | k <;> rcases c' with ⟨i', j'⟩ | k'
  · rw [cls_forced, cls_forced, ← Int.cast_add] at hc
    have r1 := rng_hole i e he
    have r2 := rng_hole i' e' he'
    obtain ⟨hi, hee⟩ := tab_adj d hd i e he i' e' he' (eq_of_cast hc (by linarith) (by linarith))
    subst hi
    have := congrArg Prod.snd hq
    rw [hee] at this
    simp only [ce, shift] at this
    push_cast at this
    have hj : j = j' := by linear_combination this
    rw [hj]
  · exfalso
    obtain ⟨m, m1, m2, hm⟩ := cls_opt z hz k'
    rw [cls_forced, hm, O_hole he', ← Int.cast_add] at hc
    have r1 := rng_hole i e he
    have := eq_of_cast hc (by simp only [rc] at r1 d1 d2 ⊢; linarith) (by simp only [rc] at r1 d1 d2 ⊢; linarith)
    simp only [rc] at this r1 d1 d2; omega
  · exfalso
    obtain ⟨m, m1, m2, hm⟩ := cls_opt z hz k
    rw [cls_forced, hm, O_hole he, ← Int.cast_add] at hc
    have r1 := rng_hole i' e' he'
    have := eq_of_cast hc (by simp only [rc] at r1 d1 d2 ⊢; linarith) (by simp only [rc] at r1 d1 d2 ⊢; linarith)
    simp only [rc] at this r1 d1 d2; omega
  · obtain ⟨m, m1, m2, hm⟩ := cls_opt z hz k
    obtain ⟨m', m1', m2', hm'⟩ := cls_opt z hz k'
    have hc' := hc
    rw [hm, hm', O_hole he, O_hole he', ← Int.cast_add] at hc'
    rcases d3 with d3 | d3
    · rw [d3, O_hole he, O_hole he'] at hq
      have hq' : z k = z k' := by
        have := hq
        simp only [ce, shift, Int.cast_zero, add_zero] at this
        exact this
      rw [hz.inj hq']
    · exfalso
      have := eq_of_cast hc' (by simp only [rc] at d1 d2 ⊢; linarith) (by simp only [rc] at d1 d2 ⊢; linarith)
      simp only [rc] at this d3; omega

/-- Lemma 3.1, holes: the function of a cell is negative at a cap exactly for the cells of the table -/
theorem phi_neg_iff [NeZero n] (hn : 7 ≤ n) (k : Kind) (c s : Cl n) : phi s (capPt k c) < 0 ↔ InHole k c s := by
  obtain ⟨h, h0, e⟩ := cap_pt hn k c
  have hT : T s (cap k c) = h * phi s (capPt k c) := by
    rw [e, map_smul, smul_eq_mul, T_apply]
    simp only [phi, a, dotProduct, Fin.sum_univ_two, Th, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  obtain ⟨h1, h2, h3⟩ := cap_sign hn k c s
  constructor
  · intro hp
    have : T s (cap k c) < 0 := by rw [hT]; exact mul_neg_of_pos_of_neg h0 hp
    by_contra hh
    by_cases b : InBd k c s
    · exact this.ne (h2 b)
    · exact absurd (h3 hh b) (not_lt.2 this.le)
  · intro hp
    have := h1 hp
    rw [hT] at this
    exact neg_of_mul_neg_right this h0.le

/-- the printed set of caps is the list that this file uses -/
theorem capSet_iff (S : Finset (Cl n)) (w : Fin 4 → ℝ) : w ∈ CapSet S ↔ ∃ c : Cp n S, w = pt (fun s : S => (s : Cl n)) (.inr c) := by
  constructor
  · rintro ⟨i, j, h | h | ⟨h | h, e⟩ | ⟨h | h, e⟩ | h⟩
    · exact ⟨.inl (4, j), by rw [h.2]; show capPt .X (i, j) = capPt .X (5 * j + ((0 : ℕ) : ZMod n), j); rw [show i = 5 * j + ((0 : ℕ) : ZMod n) by push_cast; linear_combination h.1]⟩
    · exact ⟨.inl (5, j), by rw [h.2]; show capPt .X' (i, j) = capPt .X' (5 * j + ((8 : ℕ) : ZMod n), j); rw [show i = 5 * j + ((8 : ℕ) : ZMod n) by push_cast; linear_combination h.1]⟩
    · exact ⟨.inl (0, j), by rw [e]; show capPt .D (i, j) = capPt .D (5 * j + ((19 : ℕ) : ZMod n), j); rw [show i = 5 * j + ((19 : ℕ) : ZMod n) by push_cast; linear_combination h]⟩
    · exact ⟨.inl (1, j), by rw [e]; show capPt .D (i, j) = capPt .D (5 * j + ((22 : ℕ) : ZMod n), j); rw [show i = 5 * j + ((22 : ℕ) : ZMod n) by push_cast; linear_combination h]⟩
    · exact ⟨.inl (2, j), by rw [e]; show capPt .D' (i, j) = capPt .D' (5 * j + ((16 : ℕ) : ZMod n), j); rw [show i = 5 * j + ((16 : ℕ) : ZMod n) by push_cast; linear_combination h]⟩
    · exact ⟨.inl (3, j), by rw [e]; show capPt .D' (i, j) = capPt .D' (5 * j + ((31 : ℕ) : ZMod n), j); rw [show i = 5 * j + ((31 : ℕ) : ZMod n) by push_cast; linear_combination h]⟩
    · exact ⟨.inr ⟨(i, j), h.1⟩, h.2⟩
  · rintro ⟨⟨i, j⟩ | k, rfl⟩
    · fin_cases i
      · exact ⟨5 * j + 19, j, .inr (.inr (.inl ⟨.inl (by ring), rfl⟩))⟩
      · exact ⟨5 * j + 22, j, .inr (.inr (.inl ⟨.inr (by ring), rfl⟩))⟩
      · exact ⟨5 * j + 16, j, .inr (.inr (.inr (.inl ⟨.inl (by ring), rfl⟩)))⟩
      · exact ⟨5 * j + 31, j, .inr (.inr (.inr (.inl ⟨.inr (by ring), rfl⟩)))⟩
      · refine ⟨5 * j + 0, j, .inl ⟨by ring, ?_⟩⟩
        show capPt .X (5 * j + ((0 : ℕ) : ZMod n), j) = _
        rw [Nat.cast_zero]
      · exact ⟨5 * j + 8, j, .inr (.inl ⟨by ring, rfl⟩)⟩
    · exact ⟨k.1.1, k.1.2, .inr (.inr (.inr (.inr ⟨k.2, rfl⟩)))⟩

/-- LEMMA 3.2, printed form: if two cells are equal or adjacent and each of them lies in the hole of a cap in C, then it is the same cap -/
theorem lemma_3_2 (hn : 42 ≤ n) (_h5 : n.Coprime 5) (S : Finset (Cl n)) (hS : Allowed S) {w w' : Fin 4 → ℝ} (hw : w ∈ CapSet S) (hw' : w' ∈ CapSet S)
    {s s' : Cl n} (hs : s = s' ∨ Adj s s') (h : phi s w < 0) (h' : phi s' w' < 0) : w = w' := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨c, rfl⟩ := (capSet_iff S w).1 hw
  obtain ⟨c', rfl⟩ := (capSet_iff S w').1 hw'
  rw [same_cap_index hn _ (good_of_allowed hS) c c' hs ((phi_neg_iff (by omega) _ _ _).1 h) ((phi_neg_iff (by omega) _ _ _).1 h')]

end

end PT4.PapForm
