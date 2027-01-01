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

Objects. n is a natural number, a cell is a pair s = (t, r) of residues modulo n, and an offset is a pair e = (a, b) of integers. shift c e is the cell (c_1 + a, c_2 + b). There are five kinds of caps, D, D', X, X', O. Each kind has a finite list of hole offsets and a finite list of boundary offsets; InBd k c s says that s = shift c e for a boundary offset e of the kind k, and InHole is the same for the hole offsets. The eight forced families (index 0 to 7) have the kinds and numbers (D,0), (D,5), (D,10), (D',18), (D',23), (D',28), (X,35), (X',45). fc i is the number of the family i. The relative class of an offset (a, b) is the integer rc(a, b) = a - 3 b, and the class of a cell (t, r) is the residue cls(t, r) = t - 3 r. The cap of the family i in the row r has the centre (3 r + fc i, r), so the class of its centre is fc i for every r, and the class of its cell with the offset e is fc i + rc e.

Tables. tab_bd_hole, tab_hole_hole, rng_bd and rng_hole are statements about the eight families and their finite lists of offsets, with integers only and without n. Each is a finite list of comparisons of small integers, and the proof is the evaluation of all of them. The holes of the kind D have the relative classes 0, 1; of D' they are 0, -3; of X and X' they are 0, 1, -1, -3, 3. For the eight families this gives the hole classes {0,1}, {5,6}, {10,11}, {15,18}, {20,23}, {25,28}, {32,34,35,36,38}, {42,44,45,46,48}. They are 22 different integers between 0 and 48, which is tab_hole_hole and rng_hole. The boundary classes are {-1,2,-3,3,-2,4}, the same plus 5 and plus 10, for D' in the family with the number f the integers f + {3,-6,1,-1,-2,-4}, and for X and X' with the number f the integers f + {2,-2} or f + {-6,6}, together with f + {-2,4,-4,2}. None of them is one of the 22 hole classes, and all lie between -3 and 51. This is tab_bd_hole and rng_bd.

eq_of_cast. If a and b are equal modulo n, then n divides a - b. The two hypotheses say |a - b| < n. A multiple of n with absolute value less than n is 0.

cls_shift. cls(c_1 + a, c_2 + b) = (c_1 + a) - 3 (c_2 + b) = cls(c) + (a - 3 b).

O_hole. The hole list of the kind O has the one element (0, 0).

shift_inj. Cancel the residues of a and b in c_1 + a = c'_1 + a and c_2 + b = c'_2 + b.

inBd_D, inBd_D', inBd_X, inBd_X'. Write out the six boundary offsets of the kind. For D they are (-1,0), (2,0), (0,1), (0,-1), (1,1), (1,-1), so the cells in the row j are at t = i - 1 and t = i + 2, and the cells in the rows j + 1 and j - 1 are at t = i and t = i + 1. For D' the two coordinates are exchanged. For X the offsets are (2,0), (-2,0), (1,1), (1,-1), (-1,1), (-1,-1), and for X' the two coordinates are exchanged. The rest is a rearrangement of the six cases.

far_of. Far u v says that u - v is none of the residues of 0, 1, 2, -1, -2. Suppose that u - v is the residue of an integer l with |l| <= 2. Multiply by m: the integers l m and k are equal modulo n. Also |k - l m| <= |k| + 2 |m| < n. By eq_of_cast, k = l m, so k is one of 0, m, 2 m, -m, -2 m. This is excluded by hypothesis.

=== STATEMENTS
* tab_bd_hole : For all families i and i' in {0,...,7} (i = i' is allowed), for every boundary offset e of the kind of i and every hole offset e' of the kind of i', the integers fc i + rc e and fc i' + rc e' are different. Here rc(a, b) = a - 3 b and fc i is the number of the family i in the list (D,0), (D,5), (D,10), (D',18), (D',23), (D',28), (X,35), (X',45).
  Reader verdict: FAITHFUL
* tab_hole_hole : For all families i and i' in {0,...,7}, every hole offset e of the kind of i and every hole offset e' of the kind of i': if fc i + rc e = fc i' + rc e' as integers, then i = i' and e = e'.
  Reader verdict: FAITHFUL
* rng_bd : For every family i in {0,...,7} and every boundary offset e of its kind, -3 <= fc i + rc e <= 51.
  Reader verdict: FAITHFUL
* rng_hole : For every family i in {0,...,7} and every hole offset e of its kind, 0 <= fc i + rc e <= 48.
  Reader verdict: FAITHFUL
* eq_of_cast : For a natural number n and integers a, b: if a and b have the same residue in Z/n, a - b < n and b - a < n, then a = b.
  Reader verdict: FAITHFUL
* cls_shift : For a natural number n, a cell c in (Z/n) x (Z/n) and an integer offset e = (a, b): cls(shift c e) = cls(c) + (a - 3 b) in Z/n, where cls(t, r) = t - 3 r and shift c e = (c_1 + a, c_2 + b).
  Reader verdict: FAITHFUL
* O_hole : If the integer offset e is in the hole list of the kind O, then e = (0, 0).
  Reader verdict: FAITHFUL
* shift_inj : For a natural number n, cells c, c' in (Z/n) x (Z/n) and one integer offset e: if shift c e = shift c' e, then c = c'.
  Reader verdict: FAITHFUL
* inBd_D : For a natural number n and residues i, j, t, r modulo n: the cell (t, r) is a boundary cell of the cap of kind D with the centre (i, j) if and only if r = j and (t = i - 1 or t = i + 2), or (r = j + 1 or r = j - 1) and (t = i or t = i + 1).
  Reader verdict: FAITHFUL
* inBd_D' : For a natural number n and residues i, j, t, r modulo n: the cell (t, r) is a boundary cell of the cap of kind D' with the centre (i, j) if and only if t = i and (r = j - 1 or r = j + 2), or (t = i + 1 or t = i - 1) and (r = j or r = j + 1).
  Reader verdict: FAITHFUL
* inBd_X : For a natural number n and residues i, j, t, r modulo n: the cell (t, r) is a boundary cell of the cap of kind X with the centre (i, j) if and only if r = j and (t = i - 2 or t = i + 2), or (r = j + 1 or r = j - 1) and (t = i - 1 or t = i + 1).
  Reader verdict: FAITHFUL
* inBd_X' : For a natural number n and residues i, j, t, r modulo n: the cell (t, r) is a boundary cell of the cap of kind X' with the centre (i, j) if and only if t = i and (r = j - 2 or r = j + 2), or (t = i + 1 or t = i - 1) and (r = j - 1 or r = j + 1).
  Reader verdict: FAITHFUL
* far_of : For a natural number n, residues u, v modulo n and integers m, k: if m (u - v) = k in Z/n, |k| + 2 |m| < n, and k is none of the integers 0, m, 2 m, -m, -2 m, then Far u v holds, that is, u is none of v, v + 1, v + 2 and v is none of u + 1, u + 2 in Z/n.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4.Cap

namespace Comb

/-! ### The table of classes (small integers, no n) -/
/-- relative class of a cell -/
def rc (e : ℤ × ℤ) : ℤ := e.1 - 3 * e.2

/-- class of a forced family -/
def fc (i : Fin 8) : ℤ := ((fam i).2 : ℤ)

theorem tab_bd_hole : ∀ i : Fin 8, ∀ e ∈ (fam i).1.bd, ∀ i' : Fin 8, ∀ e' ∈ (fam i').1.hole, fc i + rc e ≠ fc i' + rc e' := by
  decide +kernel

theorem tab_hole_hole : ∀ i : Fin 8, ∀ e ∈ (fam i).1.hole, ∀ i' : Fin 8, ∀ e' ∈ (fam i').1.hole, fc i + rc e = fc i' + rc e' → i = i' ∧ e = e' := by
  decide +kernel

theorem rng_bd : ∀ i : Fin 8, ∀ e ∈ (fam i).1.bd, -3 ≤ fc i + rc e ∧ fc i + rc e ≤ 51 := by decide +kernel

theorem rng_hole : ∀ i : Fin 8, ∀ e ∈ (fam i).1.hole, 0 ≤ fc i + rc e ∧ fc i + rc e ≤ 48 := by decide +kernel

section

variable {n : ℕ} {κ : Type}

/-- congruent integers at distance less than n are equal -/
theorem eq_of_cast {a b : ℤ} (h : (a : ZMod n) = (b : ZMod n)) (h1 : a - b < n) (h2 : b - a < n) : a = b := by
  have hd : (n : ℤ) ∣ a - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h, sub_self]
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by linarith, h1⟩)
  linarith

def cls (s : Cl n) : ZMod n := s.1 - 3 * s.2

theorem cls_shift (c : Cl n) (e : ℤ × ℤ) : cls (shift c e) = cls c + ((rc e : ℤ) : ZMod n) := by
  simp only [cls, shift, rc]; push_cast; ring

theorem O_hole {e : ℤ × ℤ} (h : e ∈ Kind.O.hole) : e = (0, 0) := by simpa [Kind.hole] using h

theorem shift_inj {c c' : Cl n} {e : ℤ × ℤ} (h : shift c e = shift c' e) : c = c' := by
  simp only [shift, Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 h.2

/-! ### Shapes of the boundaries -/
theorem inBd_D (i j t r : ZMod n) : InBd .D (i, j) (t, r) ↔
    (r = j ∧ (t = i - 1 ∨ t = i + 2)) ∨ ((r = j + 1 ∨ r = j - 1) ∧ (t = i ∨ t = i + 1)) := by
  simp only [InBd, Kind.bd, shift, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Prod.mk.injEq, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Int.cast_ofNat, add_zero, sub_eq_add_neg]
  tauto

theorem inBd_D' (i j t r : ZMod n) : InBd .D' (i, j) (t, r) ↔
    (t = i ∧ (r = j - 1 ∨ r = j + 2)) ∨ ((t = i + 1 ∨ t = i - 1) ∧ (r = j ∨ r = j + 1)) := by
  simp only [InBd, Kind.bd, shift, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Prod.mk.injEq, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Int.cast_ofNat, add_zero, sub_eq_add_neg]
  tauto

theorem inBd_X (i j t r : ZMod n) : InBd .X (i, j) (t, r) ↔
    (r = j ∧ (t = i - 2 ∨ t = i + 2)) ∨ ((r = j + 1 ∨ r = j - 1) ∧ (t = i - 1 ∨ t = i + 1)) := by
  simp only [InBd, Kind.bd, shift, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Prod.mk.injEq, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Int.cast_ofNat, add_zero, sub_eq_add_neg]
  tauto

theorem inBd_X' (i j t r : ZMod n) : InBd .X' (i, j) (t, r) ↔
    (t = i ∧ (r = j - 2 ∨ r = j + 2)) ∨ ((t = i + 1 ∨ t = i - 1) ∧ (r = j - 1 ∨ r = j + 1)) := by
  simp only [InBd, Kind.bd, shift, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Prod.mk.injEq, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Int.cast_ofNat, add_zero, sub_eq_add_neg]
  tauto

/-- residues u, v with m (u - v) = k are far when k is not in {0, m, 2m, -m, -2m} and all numbers are small -/
theorem far_of {u v : ZMod n} (m k : ℤ) (h : (m : ZMod n) * (u - v) = (k : ZMod n)) (h1 : |k| + 2 * |m| < n)
    (h2 : k ≠ 0 ∧ k ≠ m ∧ k ≠ 2 * m ∧ k ≠ -m ∧ k ≠ -2 * m) : Far u v := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := h2
  have b1 := abs_le.mp (le_refl |k|)
  have b2 := abs_le.mp (le_refl |m|)
  have key : ∀ l : ℤ, -2 ≤ l → l ≤ 2 → k ≠ l * m → u - v ≠ (l : ZMod n) := by
    intro l l1 l2 hl hu
    have hlm : |l * m| ≤ 2 * |m| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨l1, l2⟩) (abs_nonneg m)
    have b3 := abs_le.mp hlm
    refine hl (eq_of_cast (n := n) ?_ (by linarith) (by linarith))
    rw [← h, hu]; push_cast; ring
  refine ⟨fun e => key 0 (by norm_num) (by norm_num) (by simpa using a0) ?_, fun e => key 1 (by norm_num) (by norm_num) (by simpa using a1) ?_,
    fun e => key 2 (by norm_num) (by norm_num) a2 ?_, fun e => key (-1) (by norm_num) (by norm_num) (by simpa using a3) ?_,
    fun e => key (-2) (by norm_num) (by norm_num) a4 ?_⟩ <;> rw [e] <;> push_cast <;> ring

end

end Comb

open Comb

end PT4.Cap
