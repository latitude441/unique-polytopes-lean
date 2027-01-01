/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

This file gives definitions and one formula. n is a natural number, the indices are residues modulo n, and theta = 2 pi/n. The angle of a residue t is ang(t) = t theta, where t is represented by an integer in 0, ..., n-1 (for n = 0 by its absolute value, and theta = 0). A vector of R^5 is x = (x_0, x_1, x_2, x_3, x_4); x_4 is the homogeneous coordinate, and (x_0, x_1), (x_2, x_3) are the coordinates of the two planes.

Forms. A cell is a pair s = (t, r) of residues. Its form is T_s(x) = x_4 - cos(ang t) x_0 - sin(ang t) x_1 - cos(ang r) x_2 - sin(ang r) x_3.
Points. VE_i = (cos(ang i + theta/2), sin(ang i + theta/2), 0, 0, cos(theta/2)) is the vertex of the first polygon between the directions i and i+1, and VC_i = (cos(ang i), sin(ang i), 0, 0, cos theta). UE_j and UC_j are the same vectors in the second plane. ctr = (0, 0, 0, 0, 1).
Constants. p = 1 - cos theta, q = cos theta - cos 2 theta, Q = cos(theta/2) - cos(3 theta/2).
Caps. There are five kinds. Their vectors at the centre (i, j) are
D: p VE_i + Q UC_j; D': Q VC_i + p UE_j; X: p VC_i + q UC_j; X': q VC_i + p UC_j; O: VC_i + UC_j + p ctr.
The hole and the rim of a kind are finite lists of integer offsets (a, b); the cell is (i + a, j + b). The holes are {(0,0),(1,0)} for D, {(0,0),(0,1)} for D', {(0,0),(1,0),(-1,0),(0,1),(0,-1)} for X and X', and {(0,0)} for O. The rims are the lists in the definition Kind.bd.
Families. The eight forced families are D with the numbers 0, 5, 10, D' with the numbers 18, 23, 28, X with the number 35 and X' with the number 45. The cap of the family with the number a in the row j has the centre (3 j + a, j). There can be more caps of the kind O with given centres. The vertices are the vectors VE_i, UE_j and the caps.
Far, Dom, Plus and Side are conditions on an abstract family of linear forms F(t, r) and vectors; they say that the domino caps and the plus caps that a later argument needs exist.

T_apply. The linear form T_s is defined as the combination of the coordinate projections with these coefficients. If we evaluate the projections at x, we get the formula.

=== STATEMENTS
* T_apply : For every natural number n, every cell s = (t, r) of residues modulo n and every x in R^5: T_s(x) = x_4 - cos(ang t) x_0 - sin(ang t) x_1 - cos(ang r) x_2 - sin(ang r) x_3, where ang(t) = val(t) * 2 pi/n and val(t) is the standard representative of the residue.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4.Cap

abbrev E5 := Fin 5 → ℝ

abbrev Cl (n : ℕ) := ZMod n × ZMod n

/-! ## 1. Forms, points, levels -/
noncomputable def th (n : ℕ) : ℝ := 2 * Real.pi / n

/-- the angle of a residue -/
noncomputable def ang {n : ℕ} (t : ZMod n) : ℝ := (t.val : ℝ) * th n

/-- the form of a cell -/
noncomputable def T {n : ℕ} (s : Cl n) : Dual ℝ E5 :=
  (LinearMap.proj 4 : E5 →ₗ[ℝ] ℝ) - Real.cos (ang s.1) • (LinearMap.proj 0 : E5 →ₗ[ℝ] ℝ) - Real.sin (ang s.1) • (LinearMap.proj 1 : E5 →ₗ[ℝ] ℝ)
    - Real.cos (ang s.2) • (LinearMap.proj 2 : E5 →ₗ[ℝ] ℝ) - Real.sin (ang s.2) • (LinearMap.proj 3 : E5 →ₗ[ℝ] ℝ)

theorem T_apply {n : ℕ} (s : Cl n) (x : E5) :
    T s x = x 4 - Real.cos (ang s.1) * x 0 - Real.sin (ang s.1) * x 1 - Real.cos (ang s.2) * x 2 - Real.sin (ang s.2) * x 3 := by
  simp [T]

noncomputable def VE {n : ℕ} (i : ZMod n) : E5 := ![Real.cos (ang i + th n / 2), Real.sin (ang i + th n / 2), 0, 0, Real.cos (th n / 2)]

noncomputable def VC {n : ℕ} (i : ZMod n) : E5 := ![Real.cos (ang i), Real.sin (ang i), 0, 0, Real.cos (th n)]

noncomputable def UE {n : ℕ} (j : ZMod n) : E5 := ![0, 0, Real.cos (ang j + th n / 2), Real.sin (ang j + th n / 2), Real.cos (th n / 2)]

noncomputable def UC {n : ℕ} (j : ZMod n) : E5 := ![0, 0, Real.cos (ang j), Real.sin (ang j), Real.cos (th n)]

/-- the common centre -/
def ctr : E5 := ![0, 0, 0, 0, 1]

/-- the level of a polygon vertex -/
noncomputable def A {n : ℕ} (k : ZMod n) : ℝ := Real.cos (th n / 2) - Real.cos (ang k - th n / 2)

/-- the level of a vertex direction -/
noncomputable def M {n : ℕ} (k : ZMod n) : ℝ := Real.cos (th n) - Real.cos (ang k)

noncomputable def p (n : ℕ) : ℝ := 1 - Real.cos (th n)

noncomputable def q (n : ℕ) : ℝ := Real.cos (th n) - Real.cos (2 * th n)

noncomputable def Q (n : ℕ) : ℝ := Real.cos (th n / 2) - Real.cos (3 * th n / 2)

/-! ## 2. Caps -/
inductive Kind | D | D' | X | X' | O
  deriving DecidableEq

def Kind.hole : Kind → List (ℤ × ℤ)
  | .D => [(0, 0), (1, 0)]
  | .D' => [(0, 0), (0, 1)]
  | .X => [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]
  | .X' => [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]
  | .O => [(0, 0)]

def Kind.bd : Kind → List (ℤ × ℤ)
  | .D => [(-1, 0), (2, 0), (0, 1), (0, -1), (1, 1), (1, -1)]
  | .D' => [(0, -1), (0, 2), (1, 0), (-1, 0), (1, 1), (-1, 1)]
  | .X => [(2, 0), (-2, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)]
  | .X' => [(0, 2), (0, -2), (1, 1), (1, -1), (-1, 1), (-1, -1)]
  | .O => [(1, 0), (-1, 0), (0, 1), (0, -1)]

def shift {n : ℕ} (c : Cl n) (e : ℤ × ℤ) : Cl n := (c.1 + (e.1 : ZMod n), c.2 + (e.2 : ZMod n))

/-- the cell s is in the hole of the cap of kind k with centre c -/
def InHole {n : ℕ} (k : Kind) (c s : Cl n) : Prop := ∃ e ∈ k.hole, s = shift c e

/-- the cell s carries the cap of kind k with centre c -/
def InBd {n : ℕ} (k : Kind) (c s : Cl n) : Prop := ∃ e ∈ k.bd, s = shift c e

/-- the vertex of a cap -/
noncomputable def cap {n : ℕ} : Kind → Cl n → E5
  | .D, c => p n • VE c.1 + Q n • UC c.2
  | .D', c => Q n • VC c.1 + p n • UE c.2
  | .X, c => p n • VC c.1 + q n • UC c.2
  | .X', c => q n • VC c.1 + p n • UC c.2
  | .O, c => VC c.1 + UC c.2 + p n • ctr

/-! ## 3. The set of caps, the vertices, the table -/
/-- the eight forced families: kind and class -/
def fam : Fin 8 → Kind × ℕ := ![(.D, 0), (.D, 5), (.D, 10), (.D', 18), (.D', 23), (.D', 28), (.X, 35), (.X', 45)]

/-- forced caps (family, row) and optional caps -/
abbrev Cp (n : ℕ) (κ : Type) : Type := (Fin 8 × ZMod n) ⊕ κ

/-- vertices: the two polygons and the caps -/
abbrev Vx (n : ℕ) (κ : Type) : Type := (ZMod n ⊕ ZMod n) ⊕ Cp n κ

def kd {n : ℕ} {κ : Type} : Cp n κ → Kind
  | .inl a => (fam a.1).1
  | .inr _ => .O

/-- the centre of a cap; `z` lists the centres of the optional caps -/
def ce {n : ℕ} {κ : Type} (z : κ → Cl n) : Cp n κ → Cl n
  | .inl a => (3 * a.2 + ((fam a.1).2 : ZMod n), a.2)
  | .inr k => z k

/-- the vectors of the vertices -/
noncomputable def vx {n : ℕ} {κ : Type} (z : κ → Cl n) : Vx n κ → E5
  | .inl (.inl i) => VE i
  | .inl (.inr j) => UE j
  | .inr c => cap (kd c) (ce z c)

section

variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]

/-- residues at distance at least 3 -/
def Far (a b : ZMod n) : Prop := a ≠ b ∧ a ≠ b + 1 ∧ a ≠ b + 2 ∧ b ≠ a + 1 ∧ b ≠ a + 2

/-- a domino cap with centre (i,j) -/
def Dom (F : ZMod n → ZMod n → Dual ℝ E) (ok : ZMod n → ZMod n → Prop) (i j : ZMod n) : Prop :=
  (ok (i - 1) j ∧ ok (i + 2) j ∧ ok i (j + 1) ∧ ok (i + 1) (j + 1) ∧ ok i (j - 1) ∧ ok (i + 1) (j - 1)) ∧
  ∃ W : E, ∀ t r, ok t r → 0 ≤ F t r W ∧
    (F t r W = 0 ↔ (r = j ∧ (t = i - 1 ∨ t = i + 2)) ∨ ((r = j + 1 ∨ r = j - 1) ∧ (t = i ∨ t = i + 1)))

/-- a plus cap with centre (i,j) -/
def Plus (F : ZMod n → ZMod n → Dual ℝ E) (ok : ZMod n → ZMod n → Prop) (i j : ZMod n) : Prop :=
  (ok (i - 2) j ∧ ok (i + 2) j ∧ ok (i - 1) (j + 1) ∧ ok (i + 1) (j + 1) ∧ ok (i - 1) (j - 1) ∧ ok (i + 1) (j - 1)) ∧
  ∃ W : E, ∀ t r, ok t r → 0 ≤ F t r W ∧
    (F t r W = 0 ↔ (r = j ∧ (t = i - 2 ∨ t = i + 2)) ∨ ((r = j + 1 ∨ r = j - 1) ∧ (t = i - 1 ∨ t = i + 1)))

/-- One factor: V are the polygon vertices of this factor (columns t), U those of the other one (rows r). -/
structure Side (V U : ZMod n → E) (F : ZMod n → ZMod n → Dual ℝ E) (ok : ZMod n → ZMod n → Prop) : Prop where
  fv : ∀ t r, ok t r → ∀ i, 0 ≤ F t r (V i) ∧ (F t r (V i) = 0 ↔ t = i ∨ t = i + 1)
  fu : ∀ t r, ok t r → ∀ j, 0 ≤ F t r (U j) ∧ (F t r (U j) = 0 ↔ r = j ∨ r = j + 1)
  dom3 : ∀ j, ∃ i₁ i₂ i₃, Far i₁ i₂ ∧ Far i₁ i₃ ∧ Far i₂ i₃ ∧ Dom F ok i₁ j ∧ Dom F ok i₂ j ∧ Dom F ok i₃ j
  dom1 : ∀ i, ∃ j, Dom F ok i j
  plus : ∀ i, ∃ j, Plus F ok i j

end

end PT4.Cap
