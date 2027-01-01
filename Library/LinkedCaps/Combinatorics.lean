/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LinkedCaps.Defs
public import Library.Caps.Combinatorics

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. Cells are pairs (t,r) of residues modulo n. There are six forced families of caps, with one cap for each row j: the place of the cap (i,j) is (5j + b_i, j), and the kinds and numbers b_i are D 19, D 22, D' 16, D' 31, X 0, X' 8. An optional cap has the kind O and any place z_k. For each kind a hole and a rim are given by lists of integer offsets from the place: the hole of D is (0,0),(1,0), of D' it is (0,0),(0,1), of X and X' it is (0,0) and its four neighbours, and of O it is (0,0); the rims have six offsets (four for O). A cell is valid if it lies in no hole. The places of the optional caps are good if they are pairwise different and each place (t,r) has t - 5r = 2e+1 modulo n with an integer e, 18 <= e and 2e + 12 <= n. The residue of a cell is t - 5r modulo n, and the relative residue of an offset (u,v) is u - 5v.

cls_shift. The residue of the place c moved by the offset e is the residue of c plus the relative residue of e. So the cell with the offset e in the cap (i,j) has the residue b_i + (relative residue of e), for every j (cls_forced). The cell with the offset e at an optional cap has the residue 2m+1 + (relative residue of e) with 18 <= m and 2m+12 <= n (cls_opt; this is the definition of a good place).

Finite tables of small integers (they do not contain n and are checked by complete enumeration):
tab_bd_hole: the number b_i + (relative residue) for a rim offset of a forced family is never equal to this number for a hole offset of a forced family.
tab_hole_hole: for hole offsets of forced families these numbers determine the family and the offset.
rng_bd, rng_hole, rng_O_bd: for rim offsets of forced families the numbers are in [-6,36]; for hole offsets they are in [-5,31]; for rim offsets of O the relative residue is odd and in [-5,5].

bd_valid. Let s be a rim cell of a cap and, against the claim, a hole cell of a cap. Then the two numbers above are equal modulo n. In each case their difference is less than n in absolute value, so they are equal as integers. (For n >= 42 two numbers in [-6,36] and [-5,31] have a difference of at most 41. The numbers of an optional cap are 2m+1 + (relative residue) with 37 <= 2m+1 <= n-11.) Rim of a forced cap, hole of a forced cap: excluded by tab_bd_hole. Rim of a forced cap, hole of an optional cap: 2m+1 >= 37 > 36. Rim of an optional cap, hole of a forced cap: 2m+1 - 5 >= 32 > 31. Rim and hole of optional caps: 2m+1 + (odd number) = 2m'+1 is false by parity.

hole_inj. Let s be a hole cell of two caps. For two forced caps the two numbers are equal as integers, so by tab_hole_hole the families and the offsets agree, and then the places agree, so the rows agree. A forced and an optional cap: 2m+1 >= 37 > 31, impossible. For two optional caps the hole is the place, and different optional caps have different places.

col. If 5 is invertible modulo n, then i = 5j + b has the solution j = 5^-1*(i - b).

sides. Let x and F be a realization of the table: for each valid cell s and each vertex a, F_s(x_a) >= 0, with the value 0 exactly if a is on s. The first condition of Side is part of the table. For a cap of the kind D or X the six rim cells are valid by bd_valid, and the vector of the cap has exactly these zeros on the valid cells (inBd_D, inBd_X). So it is a domino or a plus with the place (5j + b, j) as centre. The families D 19 and D 22 give two dominoes in the row j whose first coordinates differ by 3. By col every column i is the first coordinate of a cap D 19 and of a cap X 0. With rows and columns exchanged: the family D' 31 at the row j and the family D' 16 at the row j+3 have the same column 5j+31 = 5(j+3)+16. So each column has two dominoes that differ by 3 rows. For each row j the family D' 16 gives a domino and the family X' 8 gives a plus.

=== STATEMENTS
* tab_bd_hole : For all forced families i, i', every rim offset e of the kind of i and every hole offset e' of the kind of i': b_i + rc(e) and b_(i') + rc(e') are different integers. Here (b_0, ..., b_5) = (19, 22, 16, 31, 0, 8), the kinds are D, D, D', D', X, X', and rc((u,v)) = u - 5v.
  Reader verdict: FAITHFUL
* tab_hole_hole : For all forced families i, i', every hole offset e of the kind of i and every hole offset e' of the kind of i': if the integers b_i + rc(e) and b_(i') + rc(e') are equal, then i = i' and e = e'.
  Reader verdict: FAITHFUL
* rng_bd : For every forced family i and every rim offset e of its kind, -6 <= b_i + rc(e) <= 36.
  Reader verdict: FAITHFUL
* rng_hole : For every forced family i and every hole offset e of its kind, -5 <= b_i + rc(e) <= 31.
  Reader verdict: FAITHFUL
* cls_shift : For every natural number n, every cell c = (t,r) modulo n and every integer offset e = (u,v): the residue of (t+u, r+v), first coordinate minus 5 times the second, is t - 5r + (u - 5v) in Z/n.
  Reader verdict: FAITHFUL
* cls_forced : For every family z of places of optional caps, every forced family i, every row j in Z/n and every integer offset e: the residue of the cell (5j + b_i, j) + e is b_i + rc(e) in Z/n.
  Reader verdict: FAITHFUL
* cls_opt : Let z be a good family of places of the optional caps (injective, and each place (t,r) has t - 5r = 2e+1 in Z/n for some natural number e with 18 <= e and 2e + 12 <= n). Then for each optional cap k there is an integer m with 18 <= m and 2m + 12 <= n such that for every integer offset e the residue of z_k + e is 2m + 1 + rc(e) in Z/n.
  Reader verdict: FAITHFUL
* bd_valid : Let n >= 42 and let z be good. If the cell s is in the rim of some cap (forced or optional), then s is valid: it is in the hole of no cap.
  Reader verdict: FAITHFUL
* hole_inj : Let n >= 42 and let z be good. If a cell s is in the holes of two caps c and c' (forced or optional), then c = c'.
  Reader verdict: FAITHFUL
* col : Let 5 be invertible in Z/n, b a natural number and i in Z/n. Then there is j in Z/n with i = 5j + b.
  Reader verdict: FAITHFUL
* sides : Let n >= 42, let 5 be invertible in Z/n, and let z be good. Let E be a real vector space, x_a in E for all vertices a (the vertices i of the first polygon, the vertices j of the second polygon, the caps) and F_s linear forms on E for all cells s, such that for every valid cell s = (t,r) and every vertex a: F_s(x_a) >= 0, and F_s(x_a) = 0 if and only if a is on s (t = i or t = i+1; r = j or r = j+1; s in the rim of the cap). Then the structure Side holds for the first polygon as V, the second as U, and the forms F_(t,r) of the valid cells; and it holds with the two polygons and the two coordinates exchanged. Side(V, U, F, valid) says: for valid (t,r) the forms are >= 0 at V_i with the value 0 exactly for t = i or t = i+1, and >= 0 at U_j with the value 0 exactly for r = j or r = j+1; for every j there is i such that there are dominoes with the centres (i,j) and (i+3,j); for every i there is j with a domino with the centre (i,j); for every i there is j with a plus with the centre (i,j). A domino with the centre (i,j) means that the six cells (i-1,j), (i+2,j), (i,j+1), (i+1,j+1), (i,j-1), (i+1,j-1) are valid and some vector has values >= 0 at all valid forms, with the value 0 exactly at these cells. A plus is the same for the cells (i-2,j), (i+2,j), (i-1,j+1), (i+1,j+1), (i-1,j-1), (i+1,j-1).
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Lnk
open PT4.Cap
open PT4.Cap.Comb (eq_of_cast O_hole shift_inj inBd_D inBd_D' inBd_X inBd_X')

namespace Res

/-! ### The table of residues (small integers, no n) -/

/-- relative residue of a cell -/
def rc (e : ℤ × ℤ) : ℤ := e.1 - 5 * e.2
/-- residue of a forced family -/
def fc (i : Fin 6) : ℤ := ((fam i).2 : ℤ)

theorem tab_bd_hole : ∀ i : Fin 6, ∀ e ∈ (fam i).1.bd, ∀ i' : Fin 6, ∀ e' ∈ (fam i').1.hole, fc i + rc e ≠ fc i' + rc e' := by
  decide +kernel
theorem tab_hole_hole : ∀ i : Fin 6, ∀ e ∈ (fam i).1.hole, ∀ i' : Fin 6, ∀ e' ∈ (fam i').1.hole, fc i + rc e = fc i' + rc e' → i = i' ∧ e = e' := by
  decide +kernel
theorem rng_bd : ∀ i : Fin 6, ∀ e ∈ (fam i).1.bd, -6 ≤ fc i + rc e ∧ fc i + rc e ≤ 36 := by decide +kernel
theorem rng_hole : ∀ i : Fin 6, ∀ e ∈ (fam i).1.hole, -5 ≤ fc i + rc e ∧ fc i + rc e ≤ 31 := by decide +kernel
theorem rng_O_bd : ∀ e ∈ Kind.O.bd, -5 ≤ rc e ∧ rc e ≤ 5 ∧ rc e % 2 = 1 := by decide +kernel

section
variable {n : ℕ} {κ : Type}

/-- the residue of a cell -/
def cls (s : Cl n) : ZMod n := s.1 - 5 * s.2

theorem cls_shift (c : Cl n) (e : ℤ × ℤ) : cls (shift c e) = cls c + ((rc e : ℤ) : ZMod n) := by
  simp only [cls, shift, rc]; push_cast; ring

theorem cls_forced (z : κ → Cl n) (i : Fin 6) (j : ZMod n) (e : ℤ × ℤ) :
    cls (shift (ce z (.inl (i, j))) e) = ((fc i + rc e : ℤ) : ZMod n) := by
  rw [cls_shift]; simp only [cls, ce, fc]; push_cast; ring

theorem cls_opt (z : κ → Cl n) (hz : Good z) (k : κ) :
    ∃ m : ℤ, 18 ≤ m ∧ 2 * m + 12 ≤ n ∧ ∀ e : ℤ × ℤ, cls (shift (ce z (.inr k)) e) = ((2 * m + 1 + rc e : ℤ) : ZMod n) := by
  obtain ⟨m, h1, h2, h3⟩ := hz.opt k
  refine ⟨m, by exact_mod_cast h1, by exact_mod_cast h2, fun e => ?_⟩
  have h4 : cls (ce z (.inr k)) = ((2 * m + 1 : ℕ) : ZMod n) := h3
  rw [cls_shift, h4]; push_cast; ring

end

end Res

open Res

section Modules
variable {n : ℕ} {κ : Type}

/-- (8) each rim cell of a cap is valid -/
theorem bd_valid (hn : 42 ≤ n) (z : κ → Cl n) (hz : Good z) (c : Cp n κ) (s : Cl n) (h : InBd (kd c) (ce z c) s) : Valid z s := by
  have hn' : (42 : ℤ) ≤ n := by exact_mod_cast hn
  rintro c' ⟨e', he', hs'⟩
  obtain ⟨e, he, hs⟩ := h
  have hc := congrArg cls (hs.symm.trans hs')
  rcases c with ⟨i, j⟩ | k <;> rcases c' with ⟨i', j'⟩ | k'
  · rw [cls_forced, cls_forced] at hc
    have r1 := rng_bd i e he
    have r2 := rng_hole i' e' he'
    exact tab_bd_hole i e he i' e' he' (eq_of_cast hc (by linarith) (by linarith))
  · obtain ⟨m, m1, m2, hm⟩ := cls_opt z hz k'
    rw [cls_forced, hm, O_hole he'] at hc
    have r1 := rng_bd i e he
    have := eq_of_cast hc (by simp only [rc] at r1 ⊢; linarith) (by simp only [rc] at r1 ⊢; linarith)
    simp only [rc] at this r1; omega
  · obtain ⟨m, m1, m2, hm⟩ := cls_opt z hz k
    rw [cls_forced, hm] at hc
    have r1 := rng_O_bd e he
    have r2 := rng_hole i' e' he'
    have := eq_of_cast hc (by linarith) (by linarith)
    omega
  · obtain ⟨m, m1, m2, hm⟩ := cls_opt z hz k
    obtain ⟨m', m1', m2', hm'⟩ := cls_opt z hz k'
    rw [hm, hm', O_hole he'] at hc
    have r1 := rng_O_bd e he
    have := eq_of_cast hc (by simp only [rc] at r1 ⊢; linarith) (by simp only [rc] at r1 ⊢; linarith)
    simp only [rc] at this r1; omega

/-- holes of different caps are disjoint -/
theorem hole_inj (hn : 42 ≤ n) (z : κ → Cl n) (hz : Good z) (c c' : Cp n κ) (s : Cl n) (h : InHole (kd c) (ce z c) s)
    (h' : InHole (kd c') (ce z c') s) : c = c' := by
  have hn' : (42 : ℤ) ≤ n := by exact_mod_cast hn
  obtain ⟨e, he, hs⟩ := h
  obtain ⟨e', he', hs'⟩ := h'
  have hq := hs.symm.trans hs'
  have hc := congrArg cls hq
  rcases c with ⟨i, j⟩ | k <;> rcases c' with ⟨i', j'⟩ | k'
  · rw [cls_forced, cls_forced] at hc
    have r1 := rng_hole i e he
    have r2 := rng_hole i' e' he'
    obtain ⟨hi, hee⟩ := tab_hole_hole i e he i' e' he' (eq_of_cast hc (by linarith) (by linarith))
    subst hi; subst hee
    have := congrArg Prod.snd (shift_inj hq)
    simp only [ce] at this
    rw [this]
  · exfalso
    obtain ⟨m, m1, m2, hm⟩ := cls_opt z hz k'
    rw [cls_forced, hm, O_hole he'] at hc
    have r1 := rng_hole i e he
    have := eq_of_cast hc (by simp only [rc] at r1 ⊢; linarith) (by simp only [rc] at r1 ⊢; linarith)
    simp only [rc] at this r1; omega
  · exfalso
    obtain ⟨m, m1, m2, hm⟩ := cls_opt z hz k
    rw [cls_forced, hm, O_hole he] at hc
    have r1 := rng_hole i' e' he'
    have := eq_of_cast hc (by simp only [rc] at r1 ⊢; linarith) (by simp only [rc] at r1 ⊢; linarith)
    simp only [rc] at this r1; omega
  · rw [O_hole he, O_hole he'] at hq
    rw [hz.inj (shift_inj hq)]

/-- 5 is a unit mod n: each column has a place of each family -/
theorem col (h5 : IsUnit (5 : ZMod n)) (b : ℕ) (i : ZMod n) : ∃ j : ZMod n, i = 5 * j + (b : ZMod n) := by
  obtain ⟨u, hu⟩ := h5
  refine ⟨(u⁻¹ : (ZMod n)ˣ) * (i - b), ?_⟩
  rw [← hu, ← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]

/-- the two factors of a realization -/
theorem sides (hn : 42 ≤ n) (h5 : IsUnit (5 : ZMod n)) (z : κ → Cl n) (hz : Good z) {E : Type} [AddCommGroup E] [Module ℝ E] (x : Vx n κ → E) (F : Cl n → Dual ℝ E)
    (H : Rz z x F) :
    Side (fun i => x (.inl (.inl i))) (fun j => x (.inl (.inr j))) (fun t r => F (t, r)) (fun t r => Valid z (t, r)) ∧
    Side (fun j => x (.inl (.inr j))) (fun i => x (.inl (.inl i))) (fun r t => F (t, r)) (fun r t => Valid z (t, r)) := by
  have ok : ∀ (a : Fin 6) (j : ZMod n) (s : Cl n), InBd (fam a).1 (5 * j + ((fam a).2 : ZMod n), j) s → Valid z s :=
    fun a j s h => bd_valid hn z hz (.inl (a, j)) s h
  have pt : ∀ (a : Fin 6) (j t r : ZMod n), Valid z (t, r) → 0 ≤ F (t, r) (x (.inr (.inl (a, j)))) ∧
      (F (t, r) (x (.inr (.inl (a, j)))) = 0 ↔ InBd (fam a).1 (5 * j + ((fam a).2 : ZMod n), j) (t, r)) :=
    fun a j t r h => H (t, r) h (.inr (.inl (a, j)))
  have dD : ∀ (a : Fin 6) (b : ℕ), fam a = (.D, b) → ∀ i j : ZMod n, i = 5 * j + (b : ZMod n) →
      Dom (fun t r => F (t, r)) (fun t r => Valid z (t, r)) i j := by
    intro a b ha i j hi
    have ok := ok a j
    have pt := pt a j
    simp only [ha, ← hi] at ok pt
    refine ⟨⟨ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_⟩, _, fun t r h => ⟨(pt t r h).1, (pt t r h).2.trans (inBd_D i j t r)⟩⟩ <;>
      rw [inBd_D] <;> simp
  have dD' : ∀ (a : Fin 6) (b : ℕ), fam a = (.D', b) → ∀ i j : ZMod n, i = 5 * j + (b : ZMod n) →
      Dom (fun r t => F (t, r)) (fun r t => Valid z (t, r)) j i := by
    intro a b ha i j hi
    have ok := ok a j
    have pt := pt a j
    simp only [ha, ← hi] at ok pt
    refine ⟨⟨ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_⟩, _, fun r t h => ⟨(pt t r h).1, (pt t r h).2.trans (inBd_D' i j t r)⟩⟩ <;>
      rw [inBd_D'] <;> simp
  have dX : ∀ i j : ZMod n, i = 5 * j + ((0 : ℕ) : ZMod n) → Plus (fun t r => F (t, r)) (fun t r => Valid z (t, r)) i j := by
    intro i j hi
    have ok := ok 4 j
    have pt := pt 4 j
    simp only [show fam 4 = (.X, 0) from rfl, ← hi] at ok pt
    refine ⟨⟨ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_⟩, _, fun t r h => ⟨(pt t r h).1, (pt t r h).2.trans (inBd_X i j t r)⟩⟩ <;>
      rw [inBd_X] <;> simp
  have dX' : ∀ i j : ZMod n, i = 5 * j + ((8 : ℕ) : ZMod n) → Plus (fun r t => F (t, r)) (fun r t => Valid z (t, r)) j i := by
    intro i j hi
    have ok := ok 5 j
    have pt := pt 5 j
    simp only [show fam 5 = (.X', 8) from rfl, ← hi] at ok pt
    refine ⟨⟨ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_⟩, _, fun r t h => ⟨(pt t r h).1, (pt t r h).2.trans (inBd_X' i j t r)⟩⟩ <;>
      rw [inBd_X'] <;> simp
  refine ⟨⟨fun t r h i => H (t, r) h (.inl (.inl i)), fun t r h j => H (t, r) h (.inl (.inr j)), fun j => ?_, fun i => ?_, fun i => ?_⟩,
    ⟨fun r t h j => H (t, r) h (.inl (.inr j)), fun r t h i => H (t, r) h (.inl (.inl i)), fun i => ?_, fun j => ?_, fun j => ?_⟩⟩
  · exact ⟨_, dD 0 19 rfl _ j rfl, dD 1 22 rfl _ j (by push_cast; ring)⟩
  · obtain ⟨j, hj⟩ := col h5 19 i
    exact ⟨j, dD 0 19 rfl i j hj⟩
  · obtain ⟨j, hj⟩ := col h5 0 i
    exact ⟨j, dX i j hj⟩
  · obtain ⟨j, hj⟩ := col h5 31 i
    exact ⟨j, dD' 3 31 rfl i j hj, dD' 2 16 rfl i (j + 3) (by rw [hj]; push_cast; ring)⟩
  · exact ⟨_, dD' 2 16 rfl _ j rfl⟩
  · exact ⟨_, dX' _ j rfl⟩

end Modules

end PT4.Lnk

#print axioms PT4.Lnk.bd_valid
#print axioms PT4.Lnk.hole_inj
#print axioms PT4.Lnk.sides
