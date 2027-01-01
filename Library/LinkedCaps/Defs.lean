/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Caps.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. n is a natural number, and rows and columns are elements of the integers modulo n. The file defines a finite list of families of caps that join the two polygons, and an abstract form of their incidences. A cell is a pair (column t, row j); ok(t, j) says that the cell is valid, i.e. outside the holes of the caps. A domino at i in row j (Dom) consists of a vector W and the statement that the cells i-1 and i+2 in row j and the cells i, i+1 in the rows j-1 and j+1 are valid and are exactly the cells at which W is 0. Side V U F ok collects what one polygon gives to the other: the relations between the column vectors V, the row vectors U and the cell forms F, and, for each row j, a column i such that there are dominoes at i and at i+3 in this row, together with one domino for each column and one linking vector (plus). The computations with the list of caps are in other files.

nz. If 0 < k < 10 <= n, then n does not divide k, so k is not 0 modulo n.

Side.avoid. Let j be a row. The hypothesis gives a column i with dominoes at i and at i+3 in the row j. The domino at i shows that the cells i-1 and i+2 are valid, and the domino at i+3 shows that the cells (i+3)-1 = i+2 and (i+3)+2 = i+5 are valid. So i-1, i+2 and i+5 are valid columns in the row j. Their differences are 3 and 6, which are not 0 modulo n by nz. So they are three different columns, and at least one of them is different from both a and b.

=== STATEMENTS
* nz : Let n >= 10 and let k be a natural number with 0 < k < 10. Then the class of k in the integers modulo n is not 0.
  Reader verdict: FAITHFUL
* Side.avoid : Let n >= 10, let Side V U F ok hold (the incidence hypotheses of one side, in particular: each row j has a column i with dominoes at i and i+3), and let j, a, b be integers modulo n. Then there is a column t (an integer modulo n) such that the cell (t, j) is valid, t is not a, and t is not b.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Lnk
open PT4.Cap

/-! ## 1. The set of caps, the vertices, the table -/

/-- the six forced families: kind and residue of the place -/
def fam : Fin 6 → Kind × ℕ := ![(.D, 19), (.D, 22), (.D', 16), (.D', 31), (.X, 0), (.X', 8)]

/-- forced caps (family, row) and optional caps -/
abbrev Cp (n : ℕ) (κ : Type) : Type := (Fin 6 × ZMod n) ⊕ κ
/-- vertices: the two polygons and the caps -/
abbrev Vx (n : ℕ) (κ : Type) : Type := (ZMod n ⊕ ZMod n) ⊕ Cp n κ

def kd {n : ℕ} {κ : Type} : Cp n κ → Kind
  | .inl a => (fam a.1).1
  | .inr _ => .O
/-- the place of a cap; `z` lists the places of the optional caps -/
def ce {n : ℕ} {κ : Type} (z : κ → Cl n) : Cp n κ → Cl n
  | .inl a => (5 * a.2 + ((fam a.1).2 : ZMod n), a.2)
  | .inr k => z k

/-- a cell is valid (open) when it is in no hole -/
def Valid {n : ℕ} {κ : Type} (z : κ → Cl n) (s : Cl n) : Prop := ∀ c : Cp n κ, ¬ InHole (kd c) (ce z c) s

/-- the vectors of the vertices -/
noncomputable def vx {n : ℕ} {κ : Type} (z : κ → Cl n) : Vx n κ → E5
  | .inl (.inl i) => VE i
  | .inl (.inr j) => UE j
  | .inr c => cap (kd c) (ce z c)

/-- the table: vertex a is on the facet of the valid cell s -/
def Inc {n : ℕ} {κ : Type} (z : κ → Cl n) (s : Cl n) : Vx n κ → Prop
  | .inl (.inl i) => s.1 = i ∨ s.1 = i + 1
  | .inl (.inr j) => s.2 = j ∨ s.2 = j + 1
  | .inr c => InBd (kd c) (ce z c) s

/-- the optional caps sit at different cells of odd residues 2e+1, 37 <= 2e+1 <= n - 11 -/
structure Good {n : ℕ} {κ : Type} (z : κ → Cl n) : Prop where
  inj : Function.Injective z
  opt : ∀ k, ∃ e : ℕ, 18 ≤ e ∧ 2 * e + 12 ≤ n ∧ (z k).1 - 5 * (z k).2 = ((2 * e + 1 : ℕ) : ZMod n)

section
variable {n : ℕ} {κ : Type}
/-- a realization of the table in a vector space -/
def Rz (z : κ → Cl n) {E : Type} [AddCommGroup E] [Module ℝ E] (x : Vx n κ → E) (F : Cl n → Dual ℝ E) : Prop :=
  ∀ s, Valid z s → ∀ a, 0 ≤ F s (x a) ∧ (F s (x a) = 0 ↔ Inc z s a)
end

/-! ## 2. One factor of a realization, without coordinates -/

section
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]

/-- One factor: V are the polygon vertices of this factor (columns t), U those of the other one (rows r). Each row has two linked dominoes. -/
structure Side (V U : ZMod n → E) (F : ZMod n → ZMod n → Dual ℝ E) (ok : ZMod n → ZMod n → Prop) : Prop where
  fv : ∀ t r, ok t r → ∀ i, 0 ≤ F t r (V i) ∧ (F t r (V i) = 0 ↔ t = i ∨ t = i + 1)
  fu : ∀ t r, ok t r → ∀ j, 0 ≤ F t r (U j) ∧ (F t r (U j) = 0 ↔ r = j ∨ r = j + 1)
  lnk : ∀ j, ∃ i, Dom F ok i j ∧ Dom F ok (i + 3) j
  dom1 : ∀ i, ∃ j, Dom F ok i j
  plus : ∀ i, ∃ j, Plus F ok i j

/-- small numbers are not 0 in Z/n -/
theorem nz (hn : 10 ≤ n) (k : ℕ) (h0 : 0 < k) (h1 : k < 10) : ((k : ℕ) : ZMod n) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff (ZMod n) n k] at h
  have := Nat.le_of_dvd h0 h
  omega

variable {V U : ZMod n → E} {F : ZMod n → ZMod n → Dual ℝ E} {ok : ZMod n → ZMod n → Prop}

/-- each row has a valid cell outside two given columns -/
theorem Side.avoid (hn : 10 ≤ n) (h : Side V U F ok) (j a b : ZMod n) : ∃ t, ok t j ∧ t ≠ a ∧ t ≠ b := by
  obtain ⟨i, d1, d2⟩ := h.lnk j
  have o1 := d1.1.1
  have o2 := d1.1.2.1
  have o3 := d2.1.2.1
  have n3 : (3 : ZMod n) ≠ 0 := by simpa using nz hn 3 (by norm_num) (by norm_num)
  have n6 : (6 : ZMod n) ≠ 0 := by simpa using nz hn 6 (by norm_num) (by norm_num)
  have k1 : i - 1 ≠ i + 2 := fun e => n3 (by linear_combination -e)
  have k2 : i - 1 ≠ i + 3 + 2 := fun e => n6 (by linear_combination -e)
  have k3 : i + 2 ≠ i + 3 + 2 := fun e => n3 (by linear_combination -e)
  by_cases c1 : i - 1 ≠ a ∧ i - 1 ≠ b
  · exact ⟨_, o1, c1⟩
  by_cases c2 : i + 2 ≠ a ∧ i + 2 ≠ b
  · exact ⟨_, o2, c2⟩
  refine ⟨_, o3, fun e => ?_, fun e => ?_⟩
  · have a1 : i - 1 = b := by by_contra hh; exact c1 ⟨fun e' => k2 (e'.trans e.symm), hh⟩
    have a2 : i + 2 = b := by by_contra hh; exact c2 ⟨fun e' => k3 (e'.trans e.symm), hh⟩
    exact k1 (a1.trans a2.symm)
  · have a1 : i - 1 = a := by by_contra hh; exact c1 ⟨hh, fun e' => k2 (e'.trans e.symm)⟩
    have a2 : i + 2 = a := by by_contra hh; exact c2 ⟨hh, fun e' => k3 (e'.trans e.symm)⟩
    exact k1 (a1.trans a2.symm)

end

end PT4.Lnk
