/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.Sys

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
For each name j the caps are: the S cap (kind s) and the chord caps [o1, o2 | o3, o4] of the kinds a1, a2, a3 (home), b1, b2 (copy + 12), d1, d2 (copy + 28), e1, e2 (relation, only for j + 1 < K); the offsets o1..o4 are codes relative to the code 2 P_j. `chk` gives the order, the sum and the width condition of the four numbers for each kind; `cod` says that the four codes are codes of columns below N1. Then the signs at the codes are those of `HhK`, `RrK` (`sgn`): chord caps by ch0, ch1, ch_far, S caps by the factorization at u = 0, 1, 2, the root condition at the name column and sc_side at all other columns. (I2) and `Far`: different caps have hole rows that are two apart (`rowsH`, `rowsR`). (I3): ch_I3, sc_I3 at four rim cells.

Notes on the statements. `sys`, `code`, `far` hold for all natural numbers K, N, s. `Ic K` is the index type of the caps; it is empty for K = 0.

=== STATEMENTS
* code, far : Their signs are read from codes that do not depend on s, and the holes of different caps are two rows apart.
* chk : The four numbers of each chord cap
* cod : The four codes are codes of columns below N1
* rows_eq : Caps whose rows are near each other are equal
-/

/-! # Classes: fam

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith

namespace PT4.Cls

/-- the ten kinds of caps of one name -/
inductive Kd | s | a1 | a2 | a3 | b1 | b2 | d1 | d2 | e1 | e2
  deriving DecidableEq

instance : Fintype Kd := ⟨{.s, .a1, .a2, .a3, .b1, .b2, .d1, .d2, .e1, .e2}, fun x => by cases x <;> decide⟩

namespace Kd

/-- the codes of the four columns of a chord cap, relative to the code of P_j -/
def o1 : Kd → ℤ | s => 0 | a1 => -10 | a2 => -8 | a3 => -6 | b1 => 1 | b2 => 1 | d1 => 1 | d2 => 1 | e1 => -39 | e2 => -39

def o2 : Kd → ℤ | s => 0 | a1 => 9 | a2 => 9 | a3 => 9 | b1 => 36 | b2 => 38 | d1 => 84 | d2 => 86 | e1 => 73 | e2 => 97

def o3 : Kd → ℤ | s => 0 | a1 => -2 | a2 => 0 | a3 => 1 | b1 => 12 | b2 => 14 | d1 => 28 | d2 => 30 | e1 => 9 | e2 => 1

def o4 : Kd → ℤ | s => 0 | a1 => 1 | a2 => 1 | a3 => 2 | b1 => 25 | b2 => 25 | d1 => 57 | d2 => 57 | e1 => 25 | e2 => 57

/-- the number of the chord cap in its name -/
def nr : Kd → ℤ | s => 0 | a1 => 1 | a2 => 2 | a3 => 3 | b1 => 4 | b2 => 5 | d1 => 6 | d2 => 7 | e1 => 8 | e2 => 9

/-- the kinds that use the next name -/
def rel : Kd → Prop | e1 => True | e2 => True | _ => False

theorem nr_inj {k k' : Kd} (h : k.nr = k'.nr) : k = k' := by cases k <;> cases k' <;> first | rfl | (simp only [nr] at h; omega)

theorem nr_bd {k : Kd} (h : k ≠ s) : 1 ≤ k.nr ∧ k.nr ≤ 9 := by cases k <;> first | exact absurd rfl h | (simp only [nr]; omega)

theorem o_bd {k : Kd} : -39 ≤ k.o1 ∧ k.o2 ≤ 97 ∧ (¬ k.rel → k.o2 ≤ 86) := by cases k <;> simp [o1, o2, rel]

end Kd

/-- the index type of the caps -/
abbrev Ic (K : ℕ) : Type := {c : Fin K × Kd // c.2.rel → (c.1 : ℕ) + 1 < K}

/-- the centre row of a chord cap -/
def tj (j : ℕ) (k : Kd) : ℤ := qj j + 52 + 4 * k.nr

/-- the column number with the offset o -/
noncomputable def xc (s j : ℕ) (o : ℤ) : ℝ := vl (frs s) (2 * pj j + o)

/-- the caps -/
noncomputable def CC (K s : ℕ) (c : Ic K) : Ell :=
  if c.1.2 = .s then scap (pj c.1.1) (qj c.1.1) else chord (xc s c.1.1 c.1.2.o1) (xc s c.1.1 c.1.2.o2) (xc s c.1.1 c.1.2.o3) (tj c.1.1 c.1.2)

def SH (P Q y z : ℤ) : Prop := (y = 2 * P ∧ Q + 2 < z ∧ z < Q + 49) ∨ (y = 2 * P + 1 ∧ Q < z ∧ z < Q + 51) ∨ (y = 2 * P + 2 ∧ Q + 1 < z ∧ z < Q + 50) ∨ (y = 2 * P + 4 ∧ Q + 24 < z ∧ z < Q + 27)

def SR (P Q y z : ℤ) : Prop := (y = 2 * P ∧ (z = Q + 2 ∨ z = Q + 49)) ∨ (y = 2 * P + 1 ∧ (z = Q ∨ z = Q + 51)) ∨ (y = 2 * P + 2 ∧ (z = Q + 1 ∨ z = Q + 50)) ∨ (y = 2 * P + 4 ∧ (z = Q + 24 ∨ z = Q + 27))

def CH (y1 y2 y3 y4 T y z : ℤ) : Prop := (z = T ∧ y1 < y ∧ y < y2) ∨ ((z = T + 1 ∨ z = T - 1) ∧ y3 < y ∧ y < y4)

def CR (y1 y2 y3 y4 T y z : ℤ) : Prop := (z = T ∧ (y = y1 ∨ y = y2)) ∨ ((z = T + 1 ∨ z = T - 1) ∧ (y = y3 ∨ y = y4))

/-- the hole cells and the rim cells in codes -/
def HhK (K : ℕ) (c : Ic K) (y z : ℤ) : Prop :=
  if c.1.2 = .s then SH (pj c.1.1) (qj c.1.1) y z else CH (2 * pj c.1.1 + c.1.2.o1) (2 * pj c.1.1 + c.1.2.o2) (2 * pj c.1.1 + c.1.2.o3) (2 * pj c.1.1 + c.1.2.o4) (tj c.1.1 c.1.2) y z

def RrK (K : ℕ) (c : Ic K) (y z : ℤ) : Prop :=
  if c.1.2 = .s then SR (pj c.1.1) (qj c.1.1) y z else CR (2 * pj c.1.1 + c.1.2.o1) (2 * pj c.1.1 + c.1.2.o2) (2 * pj c.1.1 + c.1.2.o3) (2 * pj c.1.1 + c.1.2.o4) (tj c.1.1 c.1.2) y z

theorem Ve' (fr : ℤ → ℝ) (p o m : ℤ) (h : o = 2 * m) : vl fr (2 * p + o) = p + m := by subst h; exact Ve fr p m

/-- the four numbers of each chord cap -/
theorem chk (s j : ℕ) {k : Kd} (hk : k ≠ .s) : (k.o1 < k.o3 ∧ k.o3 < k.o4 ∧ k.o4 < k.o2) ∧ Ch (xc s j k.o1) (xc s j k.o2) (xc s j k.o3) (xc s j k.o4) := by
  have t := tv_bd s j
  have t' := tv_bd s (j + 1)
  unfold xc
  cases k with
  | s => exact absurd rfl hk
  | a1 => refine ⟨by decide, ?_⟩; simp only [Kd.o1, Kd.o2, Kd.o3, Kd.o4]; rw [Ve' _ _ (-10) (-5) (by norm_num), Ve' _ _ (-2) (-1) (by norm_num), V9, V1]; constructor <;> push_cast <;> linarith
  | a2 => refine ⟨by decide, ?_⟩; simp only [Kd.o1, Kd.o2, Kd.o3, Kd.o4]; rw [Ve' _ _ (-8) (-4) (by norm_num), Ve' _ _ 0 0 (by norm_num), V9, V1]; constructor <;> push_cast <;> linarith
  | a3 => refine ⟨by decide, ?_⟩; simp only [Kd.o1, Kd.o2, Kd.o3, Kd.o4]; rw [Ve' _ _ (-6) (-3) (by norm_num), Ve' _ _ 2 1 (by norm_num), V9, V1]; constructor <;> push_cast <;> linarith
  | b1 => refine ⟨by decide, ?_⟩; simp only [Kd.o1, Kd.o2, Kd.o3, Kd.o4]; rw [Ve' _ _ 36 18 (by norm_num), Ve' _ _ 12 6 (by norm_num), V25, V1]; constructor <;> push_cast <;> linarith
  | b2 => refine ⟨by decide, ?_⟩; simp only [Kd.o1, Kd.o2, Kd.o3, Kd.o4]; rw [Ve' _ _ 38 19 (by norm_num), Ve' _ _ 14 7 (by norm_num), V25, V1]; constructor <;> push_cast <;> linarith
  | d1 => refine ⟨by decide, ?_⟩; simp only [Kd.o1, Kd.o2, Kd.o3, Kd.o4]; rw [Ve' _ _ 84 42 (by norm_num), Ve' _ _ 28 14 (by norm_num), V57, V1]; constructor <;> push_cast <;> linarith
  | d2 => refine ⟨by decide, ?_⟩; simp only [Kd.o1, Kd.o2, Kd.o3, Kd.o4]; rw [Ve' _ _ 86 43 (by norm_num), Ve' _ _ 30 15 (by norm_num), V57, V1]; constructor <;> push_cast <;> linarith
  | e1 => refine ⟨by decide, ?_⟩; simp only [Kd.o1, Kd.o2, Kd.o3, Kd.o4]; rw [Vm, V73, V9, V25]; constructor <;> linarith
  | e2 => refine ⟨by decide, ?_⟩; simp only [Kd.o1, Kd.o2, Kd.o3, Kd.o4]; rw [Vm, V97, V1, V57]; constructor <;> linarith

/-- the four codes are codes of columns below N1 -/
theorem cod {K : ℕ} (N : ℕ) (c : Ic K) (o : ℤ) (ho : o = c.1.2.o1 ∨ o = c.1.2.o2 ∨ o = c.1.2.o3 ∨ o = c.1.2.o4) :
    (∃ m : ℕ, m ≤ 36 * K + 100 + N ∧ 2 * pj c.1.1 + o = 2 * m) ∨ ∃ p ∈ SS K, 2 * pj c.1.1 + o = 2 * (p : ℤ) + 1 := by
  obtain ⟨⟨⟨j, hj⟩, k⟩, hk⟩ := c
  have ev : ∀ m : ℤ, o = 2 * m → -27 ≤ m → m ≤ 60 → (∃ m : ℕ, m ≤ 36 * K + 100 + N ∧ 2 * pj j + o = 2 * m) ∨ ∃ p ∈ SS K, 2 * pj j + o = 2 * (p : ℤ) + 1 := by
    intro m h1 h2 h3
    unfold pj
    exact Or.inl ⟨(27 + 36 * (j : ℤ) + m).toNat, by omega, by omega⟩
  have od : ∀ m : ℤ, o = 2 * m + 1 → (m = 0 ∨ m = 4 ∨ m = 12 ∨ m = 28 ∨ ((m = -20 ∨ m = 36 ∨ m = 48) ∧ j + 1 < K)) → (∃ m : ℕ, m ≤ 36 * K + 100 + N ∧ 2 * pj j + o = 2 * m) ∨ ∃ p ∈ SS K, 2 * pj j + o = 2 * (p : ℤ) + 1 := by
    intro m h1 h2
    unfold pj
    refine Or.inr ⟨(27 + 36 * (j : ℤ) + m).toNat, mem_SS.2 ?_, by omega⟩
    rcases h2 with h | h | h | h | ⟨h | h | h, h'⟩ <;> subst h
    · exact ⟨j, hj, by omega⟩
    · exact ⟨j, hj, by omega⟩
    · exact ⟨j, hj, by omega⟩
    · exact ⟨j, hj, by omega⟩
    · exact ⟨j, hj, by omega⟩
    · exact ⟨j + 1, h', by omega⟩
    · exact ⟨j + 1, h', by omega⟩
  simp only at ho hk ⊢
  cases k <;> simp only [Kd.o1, Kd.o2, Kd.o3, Kd.o4, Kd.rel] at ho hk <;>
    first
    | (rcases ho with h | h | h | h <;> first | (exact ev (o / 2) (by omega) (by omega) (by omega)) | (exact od (o / 2) (by omega) (by omega)))
    | (have hk' := hk trivial; rcases ho with h | h | h | h <;> first | (exact ev (o / 2) (by omega) (by omega) (by omega)) | (exact od (o / 2) (by omega) (by omega)))

/-! ## The signs -/
theorem int_sign (a b z : ℤ) (h : a < b) : (((z : ℝ) - a) * ((z : ℝ) - b) < 0 ↔ a < z ∧ z < b) ∧ (((z : ℝ) - a) * ((z : ℝ) - b) = 0 ↔ z = a ∨ z = b) := by
  have := two_sign (X := (z : ℝ)) (a := (a : ℝ)) (b := (b : ℝ)) (by exact_mod_cast h)
  exact ⟨this.1.trans (by constructor <;> (rintro ⟨p, q⟩; exact ⟨by exact_mod_cast p, by exact_mod_cast q⟩)), this.2.trans (by constructor <;> (rintro (p | p); exact Or.inl (by exact_mod_cast p); exact Or.inr (by exact_mod_cast p)))⟩

theorem sgn_ch (s j : ℕ) {k : Kd} (hk : k ≠ .s) (y z T : ℤ) :
    ((chord (xc s j k.o1) (xc s j k.o2) (xc s j k.o3) T).F (vl (frs s) y) z < 0 ↔ CH (2 * pj j + k.o1) (2 * pj j + k.o2) (2 * pj j + k.o3) (2 * pj j + k.o4) T y z) ∧
    ((chord (xc s j k.o1) (xc s j k.o2) (xc s j k.o3) T).F (vl (frs s) y) z = 0 ↔ CR (2 * pj j + k.o1) (2 * pj j + k.o2) (2 * pj j + k.o3) (2 * pj j + k.o4) T y z) := by
  have h := (chk s j hk).2
  have mo := vl_mono (fr_ok s)
  have lt : ∀ a b : ℤ, vl (frs s) a < vl (frs s) b ↔ a < b := fun a b => mo.lt_iff_lt
  have eq : ∀ a b : ℤ, vl (frs s) a = vl (frs s) b ↔ a = b := fun a b => mo.injective.eq_iff
  unfold CH CR
  by_cases e : z = T
  · subst e
    have := ch0 (T := (z : ℝ)) (X := vl (frs s) y) h
    unfold xc at this ⊢
    rw [this.1, this.2, lt, lt, eq, eq]
    constructor <;> constructor <;> intro q <;> omega
  by_cases e1 : z = T + 1 ∨ z = T - 1
  · have hz : ((z : ℝ) - T) ^ 2 = 1 := by rcases e1 with e1 | e1 <;> rw [e1] <;> push_cast <;> ring
    have := ch1 (X := vl (frs s) y) h hz
    unfold xc at this ⊢
    rw [this.1, this.2, lt, lt, eq, eq]
    constructor <;> constructor <;> intro q <;> omega
  · have hz : (4 : ℝ) ≤ ((z : ℝ) - T) ^ 2 := by
      have : z - T ≤ -2 ∨ 2 ≤ z - T := by omega
      rcases this with q | q
      · have q' : (z : ℝ) - T ≤ -2 := by exact_mod_cast q
        nlinarith
      · have q' : (2 : ℝ) ≤ (z : ℝ) - T := by exact_mod_cast q
        nlinarith
    have p := ch_far (X := vl (frs s) y) h hz
    exact ⟨⟨fun q => absurd q (not_lt.2 p.le), fun q => by omega⟩, ⟨fun q => absurd q p.ne', fun q => by omega⟩⟩

theorem sgn_s (K N s j : ℕ) {y : ℤ} (hy : Cd (36 * K + 100 + N) (SS K) y) (Q z : ℤ) :
    ((scap (pj j) Q).F (vl (frs s) y) z < 0 ↔ SH (pj j) Q y z) ∧ ((scap (pj j) Q).F (vl (frs s) y) z = 0 ↔ SR (pj j) Q y z) := by
  -- a column on the right or on the left
  have side : ∀ {x : ℝ}, (x ≤ pj j - 1 ∨ (pj j : ℝ) + 3 ≤ x) → (y < 2 * pj j ∨ 2 * pj j + 4 < y) → ((scap (pj j) Q).F x z < 0 ↔ SH (pj j) Q y z) ∧ ((scap (pj j) Q).F x z = 0 ↔ SR (pj j) Q y z) := by
    intro x hx h2
    have p := sc_side (Q := Q) (z := z) hx
    unfold SH SR
    exact ⟨⟨fun q => absurd q (not_lt.2 p.le), fun q => by omega⟩, ⟨fun q => absurd q p.ne', fun q => by omega⟩⟩
  -- a column with two integer rim rows
  have mid : ∀ {x : ℝ} (a b : ℤ), a < b → (scap (pj j) Q).F x z = ((z : ℝ) - a) * ((z : ℝ) - b) → (SH (pj j) Q y z ↔ a < z ∧ z < b) → (SR (pj j) Q y z ↔ z = a ∨ z = b) →
      ((scap (pj j) Q).F x z < 0 ↔ SH (pj j) Q y z) ∧ ((scap (pj j) Q).F x z = 0 ↔ SR (pj j) Q y z) := by
    intro x a b h e h1 h2
    rw [e, h1, h2]; exact int_sign a b z h
  rcases hy with ⟨m, -, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [vl_even]
    rcases lt_or_ge (m : ℤ) (pj j) with h | h
    · exact side (Or.inl (by have : (m : ℤ) ≤ pj j - 1 := by omega
                             exact_mod_cast this)) (by omega)
    rcases lt_or_ge (pj j + 2) (m : ℤ) with h' | h'
    · exact side (Or.inr (by have : pj j + 3 ≤ (m : ℤ) := by omega
                             exact_mod_cast this)) (by omega)
    have h3 : (m : ℤ) = pj j ∨ (m : ℤ) = pj j + 1 ∨ (m : ℤ) = pj j + 2 := by omega
    rcases h3 with e | e | e
    · refine mid (Q + 2) (Q + 49) (by omega) ?_ (by unfold SH; omega) (by unfold SR; omega)
      rw [e, scap_F]; push_cast; ring
    · refine mid (Q + 1) (Q + 50) (by omega) ?_ (by unfold SH; omega) (by unfold SR; omega)
      rw [e, scap_F]; push_cast; ring
    · refine mid (Q + 24) (Q + 27) (by omega) ?_ (by unfold SH; omega) (by unfold SR; omega)
      rw [e, scap_F]; push_cast; ring
  · have b := fr_ok s p
    obtain ⟨j', hj', hp'⟩ := mem_SS.1 hp
    by_cases e : (p : ℤ) = pj j
    · refine mid Q (Q + 51) (by omega) ?_ (by unfold SH; omega) (by unfold SR; omega)
      rw [e, V1, scap_F]
      have := tv_root s j
      push_cast
      linear_combination this
    · have far : (p : ℤ) ≤ pj j - 2 ∨ pj j + 3 ≤ (p : ℤ) := by unfold pj at e ⊢; omega
      refine side ?_ (by omega)
      rw [vl_odd]
      rcases far with h | h
      · have : ((p : ℤ) : ℝ) ≤ pj j - 2 := by exact_mod_cast h
        left; linarith
      · have : (pj j : ℝ) + 3 ≤ ((p : ℤ) : ℝ) := by exact_mod_cast h
        right; linarith

theorem code (K N s : ℕ) : Code (36 * K + 100 + N) (SS K) (frs s) (CC K s) (HhK K) (RrK K) := by
  have key : ∀ (c : Ic K) (y : ℤ), Cd (36 * K + 100 + N) (SS K) y → ∀ z : ℕ, ((CC K s c).F (vl (frs s) y) z < 0 ↔ HhK K c y z) ∧ ((CC K s c).F (vl (frs s) y) z = 0 ↔ RrK K c y z) := by
    intro c y hy z
    unfold CC HhK RrK
    by_cases h : c.1.2 = .s
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      have := sgn_s K N s c.1.1 hy (qj c.1.1) z
      simpa only [Int.cast_natCast] using this
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
      have := sgn_ch s c.1.1 h y z (tj c.1.1 c.1.2)
      simpa only [Int.cast_natCast] using this
  exact ⟨fun c y hy z => (key c y hy z).1, fun c y hy z => (key c y hy z).2⟩

/-! ## The rows -/
theorem rowsH {K : ℕ} {c : Ic K} {y z : ℤ} (h : HhK K c y z) : (c.1.2 = .s ∧ qj c.1.1 + 1 ≤ z ∧ z ≤ qj c.1.1 + 50) ∨ (c.1.2 ≠ .s ∧ tj c.1.1 c.1.2 - 1 ≤ z ∧ z ≤ tj c.1.1 c.1.2 + 1) := by
  unfold HhK at h
  by_cases e : c.1.2 = .s
  · rw [ite_eq_left e] at h; unfold SH at h; exact Or.inl ⟨e, by omega, by omega⟩
  · rw [ite_eq_right e] at h; unfold CH at h; exact Or.inr ⟨e, by omega, by omega⟩

theorem rowsR {K : ℕ} {c : Ic K} {y z : ℤ} (h : RrK K c y z) : (c.1.2 = .s ∧ qj c.1.1 ≤ z ∧ z ≤ qj c.1.1 + 51) ∨ (c.1.2 ≠ .s ∧ tj c.1.1 c.1.2 - 1 ≤ z ∧ z ≤ tj c.1.1 c.1.2 + 1) := by
  unfold RrK at h
  by_cases e : c.1.2 = .s
  · rw [ite_eq_left e] at h; unfold SR at h; exact Or.inl ⟨e, by omega, by omega⟩
  · rw [ite_eq_right e] at h; unfold CR at h; exact Or.inr ⟨e, by omega, by omega⟩

theorem idx {K : ℕ} {c c' : Ic K} (h1 : (c.1.1 : ℕ) = c'.1.1) (h2 : c.1.2 = c'.1.2) : c = c' := Subtype.ext (Prod.ext (Fin.ext h1) h2)

/-- caps whose rows are near each other are equal -/
theorem rows_eq {K : ℕ} {c c' : Ic K} {z z' : ℤ}
    (h : (c.1.2 = .s ∧ qj c.1.1 + 1 ≤ z ∧ z ≤ qj c.1.1 + 50) ∨ (c.1.2 ≠ .s ∧ tj c.1.1 c.1.2 - 1 ≤ z ∧ z ≤ tj c.1.1 c.1.2 + 1))
    (h' : (c'.1.2 = .s ∧ qj c'.1.1 ≤ z' ∧ z' ≤ qj c'.1.1 + 51) ∨ (c'.1.2 ≠ .s ∧ tj c'.1.1 c'.1.2 - 1 ≤ z' ∧ z' ≤ tj c'.1.1 c'.1.2 + 1)) (a : z ≤ z' + 1) (b : z' ≤ z + 1) : c = c' := by
  unfold tj qj at h h'
  rcases h with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases h' with ⟨e', h'⟩ | ⟨e', h'⟩
  · exact idx (by omega) (e.trans e'.symm)
  · exfalso; have := Kd.nr_bd e'; omega
  · exfalso; have := Kd.nr_bd e; omega
  · have n := Kd.nr_bd e; have n' := Kd.nr_bd e'
    exact idx (by omega) (Kd.nr_inj (by omega))

theorem weak {K : ℕ} {c : Ic K} {z : ℤ} (h : (c.1.2 = .s ∧ qj c.1.1 + 1 ≤ z ∧ z ≤ qj c.1.1 + 50) ∨ (c.1.2 ≠ .s ∧ tj c.1.1 c.1.2 - 1 ≤ z ∧ z ≤ tj c.1.1 c.1.2 + 1)) :
    (c.1.2 = .s ∧ qj c.1.1 ≤ z ∧ z ≤ qj c.1.1 + 51) ∨ (c.1.2 ≠ .s ∧ tj c.1.1 c.1.2 - 1 ≤ z ∧ z ≤ tj c.1.1 c.1.2 + 1) := by
  rcases h with h | h
  · exact Or.inl ⟨h.1, by omega, by omega⟩
  · exact Or.inr h

theorem far (K N : ℕ) : Far (36 * K + 100 + N) (100 * K + 100) (HhK K) where
  box := by
    intro c y z h
    have r := rowsH h
    have hj := c.1.1.2
    have hk := c.2
    have ob := Kd.o_bd (k := c.1.2)
    unfold HhK at h
    by_cases e : c.1.2 = .s
    · rw [ite_eq_left e] at h
      unfold SH at h
      unfold pj qj at *
      push_cast
      omega
    · rw [ite_eq_right e] at h
      have o := (chk 0 c.1.1 e).1
      have n := Kd.nr_bd e
      have o2 : 2 * pj c.1.1 + c.1.2.o2 ≤ 72 * K + 100 := by
        unfold pj
        by_cases q : c.1.2.rel
        · have := hk q; omega
        · have := ob.2.2 q; omega
      unfold CH at h
      unfold tj qj at *
      unfold pj at *
      push_cast
      omega
  sep := fun c c' y z y' z' h h' a b => rows_eq (rowsH h) (weak (rowsH h')) a b

/-! ## The system -/
theorem cols_cd {K N s : ℕ} {x : ℝ} (hx : x ∈ Cols (36 * K + 100 + N) (XS (SS K) (frs s))) : x = vl (frs s) (xi x) ∧ Cd (36 * K + 100 + N) (SS K) (xi x) := by
  have e := cols_code _ (fr_ok s) hx
  refine ⟨e, ?_⟩
  rw [e] at hx
  rcases (cols_iff _ _ (fr_ok s)).1 hx with ⟨m, h1, h2⟩ | h
  · exact Or.inl ⟨m, by omega, h2⟩
  · exact Or.inr h

theorem col_xc {K : ℕ} (N s : ℕ) (c : Ic K) (o : ℤ) (ho : o = c.1.2.o1 ∨ o = c.1.2.o2 ∨ o = c.1.2.o3 ∨ o = c.1.2.o4) : xc s c.1.1 o ∈ Cols (36 * K + 100 + N) (XS (SS K) (frs s)) :=
  (cols_iff _ _ (fr_ok s)).2 (cod N c o ho)

theorem sys (K N s : ℕ) : Sys0 (36 * K + 100 + N) (100 * K + 100) (XS (SS K) (frs s)) (CC K s) := by
  have co := code K N s
  refine ⟨good_XS (fr_ok s) SS_lt, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    unfold CC
    by_cases h : c.1.2 = .s
    · rw [ite_eq_left h]; unfold scap; norm_num
    · rw [ite_eq_right h]
      have k := (chk s c.1.1 h).2
      refine ⟨div_pos one_pos k.D, one_pos, div_pos (div_pos (pow_pos (by linarith [k.a, k.b, k.c]) 2) (by norm_num)) k.D⟩
  · intro c x z hxz
    have hj := c.1.1.2
    unfold CC
    by_cases h : c.1.2 = .s
    · rw [ite_eq_left h]
      rcases hxz with q | q
      · refine sc_side (Or.inr ?_)
        have : (pj c.1.1 + 3 : ℤ) ≤ ((36 * K + 100 + N : ℕ) : ℤ) := by unfold pj; push_cast; omega
        have : ((pj c.1.1 + 3 : ℤ) : ℝ) ≤ ((36 * K + 100 + N : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this q ⊢; linarith
      · refine sc_far (Or.inr ?_)
        have : (qj c.1.1 + 52 : ℤ) ≤ ((100 * K + 100 : ℕ) : ℤ) := by unfold qj; push_cast; omega
        have : ((qj c.1.1 + 52 : ℤ) : ℝ) ≤ ((100 * K + 100 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this q ⊢; linarith
    · rw [ite_eq_right h]
      have k := (chk s c.1.1 h).2
      rcases hxz with q | q
      · refine ch_right k (lt_of_lt_of_le ?_ q)
        obtain ⟨a, b, d⟩ := good_XS (fr_ok s) (S := SS K) (N1 := 36 * K + 100 + N) SS_lt |> fun g => (⟨g, g, g⟩ : _ ∧ _ ∧ _)
        rcases cod N c c.1.2.o2 (by simp) with ⟨m, h1, h2⟩ | ⟨p, hp, h2⟩
        · unfold xc; rw [h2, vl_even]
          have ob := Kd.o_bd (k := c.1.2)
          have hk := c.2
          have : (m : ℤ) < ((36 * K + 100 + N : ℕ) : ℤ) := by
            unfold pj at h2; push_cast; omega
          exact_mod_cast this
        · unfold xc; rw [h2]
          exact (a _ (mem_XS.2 ⟨p, hp, rfl⟩)).2.1
      · refine ch_far k ?_
        have n := Kd.nr_bd h
        have : (tj c.1.1 c.1.2 + 2 : ℤ) ≤ ((100 * K + 100 : ℕ) : ℤ) := by unfold tj qj; push_cast; omega
        have : ((tj c.1.1 c.1.2 + 2 : ℤ) : ℝ) ≤ ((100 * K + 100 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this q
        nlinarith
  · intro c
    have hj := c.1.1.2
    by_cases h : c.1.2 = .s
    · refine ⟨((27 + 36 * (c.1.1 : ℕ) : ℕ) : ℝ), Or.inr ⟨_, by omega, rfl⟩, 10 + 100 * (c.1.1 : ℕ) + 3, by omega, ?_⟩
      unfold CC; rw [ite_eq_left h, scap_F]; unfold pj qj; push_cast; norm_num
    · have n := Kd.nr_bd h
      obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = tj c.1.1 c.1.2 := ⟨(tj c.1.1 c.1.2).toNat, by unfold tj qj; omega⟩
      have k := (chk s c.1.1 h).2
      refine ⟨xc s c.1.1 c.1.2.o3, col_xc N s c _ (by simp), T, by unfold tj qj at hT; omega, ?_⟩
      have e : (T : ℝ) = ((tj c.1.1 c.1.2 : ℤ) : ℝ) := by rw [← hT]; simp
      unfold CC; rw [ite_eq_right h, e]
      exact (ch0 k).1.2 ⟨k.a, by linarith [k.b, k.c]⟩
  · intro c c' ne x hx z hz hh
    by_contra q
    obtain ⟨e, cd⟩ := cols_cd hx
    rw [e] at hh q
    have r := rowsH ((co.neg c _ cd z).1 hh)
    have r' : (c'.1.2 = .s ∧ qj c'.1.1 ≤ (z : ℤ) ∧ (z : ℤ) ≤ qj c'.1.1 + 51) ∨ (c'.1.2 ≠ .s ∧ tj c'.1.1 c'.1.2 - 1 ≤ (z : ℤ) ∧ (z : ℤ) ≤ tj c'.1.1 c'.1.2 + 1) := by
      rcases lt_or_eq_of_le (not_lt.1 q) with q | q
      · exact weak (rowsH ((co.neg c' _ cd z).1 q))
      · exact rowsR ((co.zero c' _ cd z).1 q)
    exact ne (rows_eq r r' (by omega) (by omega))
  · intro c e he
    have hj := c.1.1.2
    by_cases h : c.1.2 = .s
    · have F : ∀ u v : ℕ, u ≤ 2 → v ≤ 51 → (323 * (u : ℝ) ^ 2 - 371 * u + 98 + v * (v - 51) = 0) →
          e 0 + e 1 * ((pj c.1.1 : ℝ) + u) + e 2 * ((pj c.1.1 : ℝ) + u) ^ 2 + e 3 * ((qj c.1.1 : ℝ) + v) + e 4 * ((qj c.1.1 : ℝ) + v) ^ 2 = 0 := by
        intro u v hu hv q
        have := he ((27 + 36 * (c.1.1 : ℕ) + u : ℕ) : ℝ) (Or.inr ⟨_, by omega, rfl⟩) (10 + 100 * (c.1.1 : ℕ) + v) (by omega) (by
          unfold CC; rw [ite_eq_left h, scap_F, ← q]; unfold pj qj; push_cast; ring)
        unfold pj qj; push_cast at this ⊢; linarith
      refine ⟨e 4, ?_⟩
      unfold CC; rw [ite_eq_left h]
      refine sc_I3 e ?_ ?_ ?_ ?_
      · have := F 0 2 (by omega) (by omega) (by norm_num); push_cast at this; linarith
      · have := F 0 49 (by omega) (by omega) (by norm_num); push_cast at this; linarith
      · have := F 1 1 (by omega) (by omega) (by norm_num); push_cast at this; linarith
      · have := F 2 24 (by omega) (by omega) (by norm_num); push_cast at this; linarith
    · have n := Kd.nr_bd h
      have k := (chk s c.1.1 h).2
      obtain ⟨T, hT⟩ : ∃ T : ℕ, ((T + 1 : ℕ) : ℤ) = tj c.1.1 c.1.2 := ⟨(tj c.1.1 c.1.2 - 1).toNat, by unfold tj qj; omega⟩
      have hT' : T + 2 ≤ 100 * K + 100 := by unfold tj qj at hT; omega
      have eT : ((tj c.1.1 c.1.2 : ℤ) : ℝ) = (T : ℝ) + 1 := by rw [← hT]; push_cast; ring
      have eC : CC K s c = chord (xc s c.1.1 c.1.2.o1) (xc s c.1.1 c.1.2.o2) (xc s c.1.1 c.1.2.o3) (tj c.1.1 c.1.2) := by unfold CC; rw [ite_eq_right h]
      rw [eC] at he ⊢
      refine ch_I3 k e ?_ ?_ ?_ ?_
      · have := he _ (col_xc N s c _ (Or.inl rfl)) (T + 1) (by omega) (by push_cast; rw [← eT]; exact (ch0 k).2.2 (Or.inl rfl))
        push_cast at this; rw [eT]; exact this
      · have := he _ (col_xc N s c _ (Or.inr (Or.inl rfl))) (T + 1) (by omega) (by push_cast; rw [← eT]; exact (ch0 k).2.2 (Or.inr rfl))
        push_cast at this; rw [eT]; exact this
      · have := he _ (col_xc N s c _ (Or.inr (Or.inr (Or.inl rfl)))) (T + 2) (by omega) ((ch1 k (by rw [eT]; push_cast; ring)).2.2 (Or.inl rfl))
        push_cast at this; rw [eT]; rw [show (T : ℝ) + 1 + 1 = T + 2 by ring]; exact this
      · have := he _ (col_xc N s c _ (Or.inr (Or.inr (Or.inl rfl)))) T (by omega) ((ch1 k (by rw [eT]; ring)).2.2 (Or.inl rfl))
        rw [eT, show (T : ℝ) + 1 - 1 = T by ring]; exact this

end PT4.Cls
