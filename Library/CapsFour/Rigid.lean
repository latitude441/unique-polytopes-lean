/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsFour.Defs
public import Library.DimSix.Main
public import Library.Caps.Level
public import Library.Caps.Combinatorics
public import Library.Caps.Kernel
public import Library.Caps.Planes
public import Library.Caps.Centre
public import Library.Caps.Levels
public import Library.Caps.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. The cells are the pairs (t,r) in (Z/n) x (Z/n). The class of a cell is t - 3r in Z/n. There are eight families of forced caps. The family number i has a kind (D, D, D, D', D', D', X, X') and a class c_i in 0, 5, 10, 18, 23, 28, 35, 45; its caps have the centres (3j + c_i, j) for j in Z/n. Each kind has a finite list of offsets of its hole cells and a finite list of offsets of its rim cells. The relative class of an offset (a,b) is a - 3b. FB(s) says that the cell s is in the rim of a forced cap, and FV(s) that it is in no hole of a forced cap.

cls_fce. The class of the cell with offset e from the centre (3j + c_i, j) is c_i + (relative class of e), because (3j + c_i) - 3j = c_i.

fb_fv. Let n >= 55 and let s be a rim cell of a forced cap (i,j) with offset e. Suppose that s is also a hole cell of (i',j') with offset e'. The two formulas for the class agree modulo n. The integers c_i + rc(e) lie from -3 to 51 (rng_bd) and c_i' + rc(e') from 0 to 48 (rng_hole), so their difference is smaller than n in absolute value, and they are equal as integers. The finite table of the offsets shows that this does not occur (tab_bd_hole).

fh_inj. Let s be a hole cell of (i,j) with offset e and of (i',j') with offset e'. As before the integers c_i + rc(e) and c_i' + rc(e') are equal. The finite table shows that they are different for different pairs (tab_hole_hole), so i = i' and e = e'. The two centres then agree, and their second coordinates give j = j'.

col'. If 3 is a unit modulo n, take j = 3^(-1) (i - b).

gspan_top. The listed vectors gx are the vertices of two regular n-gons, the forced cap vectors and further vectors w. The vectors without w already span the space R^5 (span_top, applied with no optional cap), so all of them span it.

=== STATEMENTS
* cls_fce : For every natural number n, every family i in 0..7, every j in Z/n and every integer pair e: the class (first coordinate minus 3 times the second) of the cell with offset e from the centre of the forced cap (i,j) is the class modulo n of the integer c_i + (e_1 - 3 e_2), where c_i is the class number of the family i.
  Reader verdict: FAITHFUL
* fb_fv : Let n >= 55. If a cell is in the rim of a forced cap, then it is in the hole of no forced cap.
  Reader verdict: FAITHFUL
* fh_inj : Let n >= 55. If a cell s is in the hole of the forced cap a = (i,j) and in the hole of the forced cap a' = (i',j'), then a = a'.
  Reader verdict: FAITHFUL
* col' : If 3 is a unit in Z/n, then for each natural number b and each i in Z/n there is a j in Z/n with i = 3j + b.
  Reader verdict: FAITHFUL
* gspan_top : Let n >= 55 and let w be any family (with any index type) of vectors of R^5. Then the vectors of the two polygons, the vectors of the forced caps and the vectors w together span R^5. (No condition on 3 modulo n and none on w.)
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4.Cap

namespace Gen

open Comb Ker

section

variable {n : ℕ} {κ : Type}

/-! ### 1. The forced caps (class table) -/
theorem cls_fce (i : Fin 8) (j : ZMod n) (e : ℤ × ℤ) : cls (shift (fce (i, j)) e) = ((fc i + rc e : ℤ) : ZMod n) := by
  rw [cls_shift]; simp only [cls, fce, fc]; push_cast; ring

theorem fb_fv (hn : 55 ≤ n) (s : Cl n) (h : FB s) : FV s := by
  have hn' : (55 : ℤ) ≤ n := by exact_mod_cast hn
  rintro ⟨i', j'⟩ ⟨e', he', hs'⟩
  obtain ⟨⟨i, j⟩, e, he, hs⟩ := h
  have hc := congrArg cls (hs.symm.trans hs')
  rw [cls_fce, cls_fce] at hc
  have r1 := rng_bd i e he
  have r2 := rng_hole i' e' he'
  exact tab_bd_hole i e he i' e' he' (eq_of_cast hc (by linarith) (by linarith))

theorem fh_inj (hn : 55 ≤ n) (a a' : Fin 8 × ZMod n) (s : Cl n) (h : InHole (fam a.1).1 (fce a) s) (h' : InHole (fam a'.1).1 (fce a') s) : a = a' := by
  have hn' : (55 : ℤ) ≤ n := by exact_mod_cast hn
  obtain ⟨i, j⟩ := a
  obtain ⟨i', j'⟩ := a'
  obtain ⟨e, he, hs⟩ := h
  obtain ⟨e', he', hs'⟩ := h'
  have hq := hs.symm.trans hs'
  have hc := congrArg cls hq
  rw [cls_fce, cls_fce] at hc
  have r1 := rng_hole i e he
  have r2 := rng_hole i' e' he'
  obtain ⟨hi, hee⟩ := tab_hole_hole i e he i' e' he' (eq_of_cast hc (by linarith) (by linarith))
  subst hi; subst hee
  have := congrArg Prod.snd (shift_inj hq)
  simp only [fce] at this
  rw [this]

theorem col' (h3 : IsUnit (3 : ZMod n)) (b : ℕ) (i : ZMod n) : ∃ j : ZMod n, i = 3 * j + (b : ZMod n) := by
  obtain ⟨u, hu⟩ := h3
  refine ⟨(u⁻¹ : (ZMod n)ˣ) * (i - b), ?_⟩
  rw [← hu, ← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]

end

section

variable {n : ℕ} [NeZero n] {κ : Type}

/-- the listed vectors without general caps, as the case of no optional cap -/
def z0 (n : ℕ) : Fin 0 → Cl n := fun k => k.elim0

theorem gspan_top (hn : 55 ≤ n) (w : κ → E5) : Submodule.span ℝ (Set.range (gx n w)) = ⊤ := by
  rw [eq_top_iff, ← span_top hn (z0 n)]
  refine Submodule.span_mono ?_
  rintro _ ⟨a, rfl⟩
  rcases a with (i | j) | (a | k)
  · exact ⟨.inl (.inl i), rfl⟩
  · exact ⟨.inl (.inr j), rfl⟩
  · exact ⟨.inr (.inl a), rfl⟩
  · exact k.elim0

end

end Gen

end PT4.Cap
