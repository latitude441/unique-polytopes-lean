/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagCounterexample.Layout
public import Library.GridForms.Grid

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. It serves Lemma 10.3 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

OBJECTS. Let N_1, M_1 be naturals and Y a finite set of reals; Good means that each y in Y satisfies 0 < y < N_1 and is not an integer. The columns are the elements of Y and the integers 0, ..., N_1 + 100, in increasing order col(0) < col(1) < ...; there are nn = N_1 + |Y| + 101 of them. The rows are 0, ..., M_1 + 100. An ellipse function is F(x, z) = la(x-c)^2 + mu(z-d)^2 - rho. The four basic caps D, D', X, X' at (i, j) are eD, eD', eX, eX'; for a column number t the cap Dcol(t, j) has the zeros col(t-1), col(t+1) in the rows j and j+1. For a row j let p = N_1 + 60 if M_1 + 57 <= j <= M_1 + 97, and p = N_1 otherwise. For a real x let q = M_1 + 60 if N_1 - 3 <= x <= N_1 + 37, and q = M_1 otherwise. The set C0 consists of: for each row 1 <= j <= M_1 + 99, D(p + 1 + 4s + 2(j mod 2), j) for s = 0, 1, 2, D'(p + 15 + 3(j mod 3), j) if j <= M_1 + 98, and X'(p + 24 + 3(j mod 4), j) if 2 <= j <= M_1 + 98; for each column number 1 <= t <= nn - 2 with x = col(t), Dcol(t, q + 1 + 4s + 2(t mod 2)) for s = 0, 1, 2, and if x is an integer i, D(i, q + 15 + 3(i mod 3)) for i <= N_1 + 98 and X(i, q + 24 + 3(i mod 4)) for 2 <= i <= N_1 + 98; and the three level caps 15(x - N_1 - 40)^2 + (z - M_1 - 45)^2 - 64, 15(x - N_1 - 48)^2 + 4(z - M_1 - 45)^2 - 256 and (x - N_1 - 47)^2 + 15(z - M_1 - 56)^2 - 64. A name of a cap is one of these cases with its indices; Ok is the range of the indices, and capP is the function of a name.
For signs a column is described by its number t and by y = 2 floor(x) + (0 if x is an integer, 1 if not); then x < i if and only if y < 2i. HolP and NonP are explicit lists of cells (t, y, z) for each name; the first contains all cells where the cap is negative, the second all where it is <= 0.

formulas. Expand the squares.
qx_nat. For a natural i the conditions N_1 - 3 <= i <= N_1 + 37 in the reals and N_1 <= i + 3, i <= N_1 + 37 in the naturals are the same.
col_zero. All columns are >= 0 and 0 is one of them, so it is the first.
mem_C0. Go through the cases of the definition; an integer column i of C0 is the column with some number t, and i <= N_1 + 98 excludes the last ones.
qs. The columns with numbers from N_1 + |Y| on are the integers N_1, N_1 + 1, ..., so q is M_1 + 60 for the first 38 of them and M_1 after that. The column just before N_1 is at least N_1 - 1, so its q is M_1 + 60. For the smaller columns only the two possible values are recorded.
signsP. For a column cap Dcol(u, j) use the general sign lemma sC for an increasing function: the value is negative only for t = u and z = j or j+1, and <= 0 only at the cells of the list NonP. For the other names it is the sign lemma c0_signs.
sepP. Let a cell be a hole cell of c and a hole or rim cell of c'. For two column caps, the lists force neighbouring column numbers; the block and the parity term 2(t mod 2) then force the same column and the same s. For a column cap and another cap, compare the box of the other cap (lemma non_pl) with the block q of the column: the two boxes are disjoint in all cases of qs. For two caps that are not column caps it is the separation lemma sep0.
outP. A column cap has all its cells in rows >= q >= M_1. The others are covered by the lemma non_out.
edgeP. Compare the explicit hole list with the ranges of the indices; a hole cell is at a column number and a row that are neither the first nor the last.

=== STATEMENTS
* formulas : For real i, j, x, z: D(i,j) has the value (x-i)(x-i-1)/2 + (z-j)^2 - 1, D'(i,j) the value (x-i)^2 - 1 + (z-j)(z-j-1)/2, X(i,j) the value ((x-i)^2-1)/3 + (z-j)^2 - 1, and X'(i,j) the value (x-i)^2 - 1 + ((z-j)^2-1)/3.
  Reader verdict: FAITHFUL
* qx_nat : For a natural i the number q of the real column i (M_1 + 60 if N_1 - 3 <= i <= N_1 + 37, else M_1) is the number of the same name in the definition with naturals (M_1 + 60 if N_1 <= i + 3 and i <= N_1 + 37, else M_1).
  Reader verdict: FAITHFUL
* col_zero : If Y is Good (each y in Y has 0 < y < N_1 and is not an integer), the column with the number 0 is 0.
  Reader verdict: FAITHFUL
* mem_C0 : If Y is Good and N_1 >= 1, an ellipse w is in the set C0 if and only if w is the cap of some name whose indices are in the allowed ranges.
  Reader verdict: FAITHFUL
* qs : If Y is Good and N_1 >= 1, and k = |Y|, then for each column number u <= N_1 + k + 99 with value q(u) = q(col u): if N_1 + k <= u <= N_1 + k + 37, q(u) = M_1 + 60; if u > N_1 + k + 37, q(u) = M_1; if u + 1 = N_1 + k, q(u) = M_1 + 60; and if u + 1 < N_1 + k, q(u) is M_1 or M_1 + 60.
  Reader verdict: FAITHFUL
* signsP : Let Y be Good, c an allowed name, t < nn a column number and r a natural row. If the cap c is negative at (col t, r), then the cell is in the explicit hole list of c; if it is <= 0 there, the cell is in the explicit list of hole and rim cells of c. (Only these two implications are stated, not the converses.)
  Reader verdict: FAITHFUL
* sepP : Let q satisfy the four conditions of qs, and let (t, y) be compatible as a column number and doubled coordinate (either t < N_1 + k and y < 2N_1, or t >= N_1 + k and y = 2(t - k)). If the cell (t, y, z) is in the hole list of an allowed name c and in the hole-and-rim list of an allowed name c', then c = c'.
  Reader verdict: FAITHFUL
* outP : Under the same conditions on q and (t, y), if the cell is in the hole-and-rim list of an allowed name, then 2N_1 <= y (the column is at N_1 or to the right of it) or M_1 <= z.
  Reader verdict: FAITHFUL
* edgeP : Let N_1 >= 1, q and (t, y) as in sepP, and assume that t = 0 implies y = 0. If the cell (t, y, z) is in the hole list of an allowed name, then t is not 0, t is not N_1 + k + 100, z is not 0 and z is not M_1 + 100.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open PT4.Arith

namespace PT4.PapForm

/-! ## 1. The printed set C0 -/
/-- p for the row j -/
def pj (N1 M1 j : ℕ) : ℕ := if M1 + 57 ≤ j ∧ j ≤ M1 + 97 then N1 + 60 else N1

open Classical in
/-- q for the column x -/
noncomputable def qx (N1 M1 : ℕ) (x : ℝ) : ℕ := if (N1 : ℝ) - 3 ≤ x ∧ x ≤ N1 + 37 then M1 + 60 else M1

/-- D'_x(j) for the column number t: (10.1) -/
noncomputable def Dcol (N1 : ℕ) (Y : Finset ℝ) (t : ℕ) (j : ℕ) : Ell := eC (col N1 Y (t - 1)) (col N1 Y t) (col N1 Y (t + 1)) j

/-- the caps of the paper as functions: the formulas of Table 9.1 and of (10.1) -/
theorem formulas (i j x z : ℝ) : (eD i j).F x z = (x - i) * (x - i - 1) / 2 + (z - j) ^ 2 - 1 ∧ (eD' i j).F x z = (x - i) ^ 2 - 1 + (z - j) * (z - j - 1) / 2 ∧
    (eX i j).F x z = ((x - i) ^ 2 - 1) / 3 + (z - j) ^ 2 - 1 ∧ (eX' i j).F x z = (x - i) ^ 2 - 1 + ((z - j) ^ 2 - 1) / 3 := by
  simp only [eD, eD', eX, eX', Ell.F]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- the set C0: row services, column services, level caps -/
def C0 (N1 M1 : ℕ) (Y : Finset ℝ) : Set Ell := {w |
  (∃ j, 1 ≤ j ∧ j ≤ M1 + 100 - 1 ∧ (
    (∃ s, s < 3 ∧ w = eD ((pj N1 M1 j + (1 + 4 * s + 2 * (j % 2)) : ℕ) : ℝ) j) ∨
    (j ≤ M1 + 100 - 2 ∧ w = eD' ((pj N1 M1 j + 15 + 3 * (j % 3) : ℕ) : ℝ) j) ∨
    (2 ≤ j ∧ j ≤ M1 + 100 - 2 ∧ w = eX' ((pj N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℝ) j))) ∨
  (∃ t, 1 ≤ t ∧ t + 2 ≤ nn N1 Y ∧ (
    (∃ s, s < 3 ∧ w = Dcol N1 Y t (qx N1 M1 (col N1 Y t) + (1 + 4 * s + 2 * (t % 2)))) ∨
    ∃ i : ℕ, col N1 Y t = i ∧ (
      (i ≤ N1 + 100 - 2 ∧ w = eD i ((qx N1 M1 i + 15 + 3 * (i % 3) : ℕ) : ℝ)) ∨
      (2 ≤ i ∧ i ≤ N1 + 100 - 2 ∧ w = eX i ((qx N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℝ))))) ∨
  w = ⟨15, 1, 64, N1 + 40, M1 + 45⟩ ∨ w = ⟨15, 4, 256, N1 + 48, M1 + 45⟩ ∨ w = ⟨1, 15, 64, N1 + 47, M1 + 56⟩}

section

variable {N1 M1 : ℕ} {Y : Finset ℝ}

/-- the caps with the names that this file uses -/
noncomputable def capP (N1 M1 : ℕ) (Y : Finset ℝ) : Ix0 → Ell
  | .cdom u s => Dcol N1 Y u (qx N1 M1 (col N1 Y u) + (1 + 4 * (s : ℕ) + 2 * (u % 2)))
  | c => cap0 N1 M1 Y c

theorem qx_nat (i : ℕ) : qx N1 M1 (i : ℝ) = PC N1 M1 i := by
  unfold qx PC
  have : ((N1 : ℝ) - 3 ≤ i ∧ (i : ℝ) ≤ N1 + 37) ↔ (N1 ≤ i + 3 ∧ i ≤ N1 + 37) := by
    constructor
    · rintro ⟨a, b⟩; exact ⟨by have : (N1 : ℝ) ≤ i + 3 := by linarith
                               exact_mod_cast this, by exact_mod_cast b⟩
    · rintro ⟨a, b⟩
      have a' : (N1 : ℝ) ≤ i + 3 := by exact_mod_cast a
      exact ⟨by linarith, by exact_mod_cast b⟩
  simp only [this]

theorem col_zero (hg : Good N1 Y) : col N1 Y 0 = 0 := by
  obtain ⟨t, ht, e⟩ := col_surj hg (x := 0) (Or.inr ⟨0, by omega, by simp⟩)
  rcases Nat.eq_zero_or_pos t with h | h
  · rw [← h]; exact e
  · have a := col_mono hg h ht
    rw [e] at a
    rcases col_mem hg (t := 0) (by simp only [nn]; omega) with b | ⟨k, -, b⟩
    · exact absurd a (not_lt.2 (hg _ b).1.le)
    · rw [b] at a; exact absurd a (not_lt.2 (Nat.cast_nonneg k))

theorem col_last (hg : Good N1 Y) : col N1 Y (nn N1 Y - 1) = ((N1 + 100 : ℕ) : ℝ) := by
  have := col_big hg 100 le_rfl
  rw [show nn N1 Y - 1 = N1 + Y.card + 100 by simp only [nn]; omega, this]; push_cast; ring

theorem mem_C0 (hg : Good N1 Y) (h1 : 1 ≤ N1) (w : Ell) : w ∈ C0 N1 M1 Y ↔ ∃ c : Ix0, c.Ok N1 M1 Y.card ∧ w = capP N1 M1 Y c := by
  constructor
  · rintro (⟨j, a, b, (⟨s, hs, rfl⟩ | ⟨h, rfl⟩ | ⟨h, h', rfl⟩)⟩ | ⟨t, a, b, (⟨s, hs, rfl⟩ | ⟨i, hi, (⟨h, rfl⟩ | ⟨h, h', rfl⟩)⟩)⟩ | rfl | rfl | rfl)
    · refine ⟨.rdom j ⟨s, hs⟩, ⟨a, by omega⟩, ?_⟩
      simp only [capP, cap0, pj, PR, ← Nat.add_assoc]
    · exact ⟨.rD j, ⟨a, by omega⟩, rfl⟩
    · exact ⟨.rX j, ⟨h, by omega⟩, rfl⟩
    · exact ⟨.cdom t ⟨s, hs⟩, ⟨a, by simp only [nn] at b; omega⟩, rfl⟩
    · refine ⟨.cD i, ⟨?_, by omega⟩, by simp only [capP, cap0, qx_nat]⟩
      have := col_mono hg (show 0 < t by omega) (by omega)
      rw [col_zero hg, hi] at this
      exact_mod_cast this
    · exact ⟨.cX i, ⟨h, by omega⟩, by simp only [capP, cap0, qx_nat]⟩
    · exact ⟨.L1, trivial, rfl⟩
    · exact ⟨.L2, trivial, rfl⟩
    · exact ⟨.L3, trivial, rfl⟩
  · have num : ∀ i : ℕ, 1 ≤ i → i ≤ N1 + 98 → ∃ t, 1 ≤ t ∧ t + 2 ≤ nn N1 Y ∧ col N1 Y t = i := by
      intro i hi hi'
      obtain ⟨t, ht, e⟩ := col_surj hg (x := (i : ℝ)) (Or.inr ⟨i, by omega, rfl⟩)
      refine ⟨t, ?_, ?_, e⟩
      · rcases Nat.eq_zero_or_pos t with h | h
        · rw [h, col_zero hg] at e
          have : 0 = i := by exact_mod_cast e
          omega
        · exact h
      · by_contra k
        have : t = nn N1 Y - 1 := by omega
        rw [this, col_last hg] at e
        have : N1 + 100 = i := by exact_mod_cast e
        omega
    rintro ⟨c, hc, rfl⟩
    cases c with
    | rdom j s => exact .inl ⟨j, hc.1, by have := hc.2; omega, .inl ⟨s, s.isLt, by simp only [capP, cap0, pj, PR, ← Nat.add_assoc]⟩⟩
    | rD j => exact .inl ⟨j, hc.1, by have := hc.2; omega, .inr (.inl ⟨by have := hc.2; omega, rfl⟩)⟩
    | rX j => exact .inl ⟨j, by have := hc.1; omega, by have := hc.2; omega, .inr (.inr ⟨hc.1, by have := hc.2; omega, rfl⟩)⟩
    | cdom t s => exact .inr (.inl ⟨t, hc.1, by have := hc.2; simp only [nn]; omega, .inl ⟨s, s.isLt, rfl⟩⟩)
    | cD i =>
      obtain ⟨t, a, b, e⟩ := num i hc.1 hc.2
      exact .inr (.inl ⟨t, a, b, .inr ⟨i, e, .inl ⟨by have := hc.2; omega, by simp only [capP, cap0, qx_nat]⟩⟩⟩)
    | cX i =>
      obtain ⟨t, a, b, e⟩ := num i (by have := hc.1; omega) hc.2
      exact .inr (.inl ⟨t, a, b, .inr ⟨i, e, .inr ⟨hc.1, by have := hc.2; omega, by simp only [capP, cap0, qx_nat]⟩⟩⟩)
    | L1 => exact .inr (.inr (.inl rfl))
    | L2 => exact .inr (.inr (.inr (.inl rfl)))
    | L3 => exact .inr (.inr (.inr (.inr rfl)))

/-! ## 3. Signs and separation -/
/-- the hole cells of a cap -/
def HolP (N1 M1 k : ℕ) (q : ℕ → ℕ) (t y z : ℤ) : Ix0 → Prop
  | .cdom u s => hC u ((q u + (1 + 4 * (s : ℕ) + 2 * (u % 2)) : ℕ) : ℤ) t z
  | c => Hol N1 M1 k t y z c

/-- hole and rim cells of a cap -/
def NonP (N1 M1 k : ℕ) (q : ℕ → ℕ) (t y z : ℤ) : Ix0 → Prop
  | .cdom u s => nC u ((q u + (1 + 4 * (s : ℕ) + 2 * (u % 2)) : ℕ) : ℤ) t z
  | c => Non N1 M1 k t y z c

/-- what is used of the blocks of the columns -/
def QS (N1 M1 k : ℕ) (q : ℕ → ℕ) : Prop := ∀ u, u ≤ N1 + k + 99 →
  (N1 + k ≤ u ∧ u ≤ N1 + k + 37 ∧ q u = M1 + 60) ∨ (N1 + k + 37 < u ∧ q u = M1) ∨ (u + 1 = N1 + k ∧ q u = M1 + 60) ∨ (u + 1 < N1 + k ∧ (q u = M1 ∨ q u = M1 + 60))

theorem qs (hg : Good N1 Y) (h1 : 1 ≤ N1) : QS N1 M1 Y.card (fun u => qx N1 M1 (col N1 Y u)) := by
  intro u hu
  have hu' : u < nn N1 Y := by simp only [nn]; omega
  rcases (by omega : N1 + Y.card ≤ u ∨ u + 1 = N1 + Y.card ∨ u + 1 < N1 + Y.card) with h | h | h
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
    have e := col_big hg q (by omega)
    have e' : col N1 Y (N1 + Y.card + q) = ((N1 + q : ℕ) : ℝ) := by rw [e]; push_cast; ring
    show _ ∨ _
    simp only [e', qx_nat]
    have := PC_spec N1 M1 (N1 + q)
    omega
  · refine .inr (.inr (.inl ⟨h, ?_⟩))
    have a := col_mono hg (show u < N1 + Y.card by omega) (by simp only [nn]; omega)
    have e := col_big hg 0 (by omega)
    rw [add_zero, Nat.cast_zero, add_zero] at e
    rw [e] at a
    have b : ((N1 - 1 : ℕ) : ℝ) ≤ col N1 Y u := by
      obtain ⟨t, ht, e'⟩ := col_surj hg (x := ((N1 - 1 : ℕ) : ℝ)) (Or.inr ⟨N1 - 1, by omega, rfl⟩)
      have : col N1 Y t < col N1 Y (N1 + Y.card) := by rw [e, e']; exact_mod_cast (by omega : N1 - 1 < N1)
      have := (col_lt_iff hg ht (by simp only [nn]; omega)).1 this
      rcases Nat.lt_or_ge t u with k | k
      · rw [← e']; exact (col_mono hg k hu').le
      · rw [← e', show t = u by omega]
    rw [Nat.cast_sub h1, Nat.cast_one] at b
    show qx N1 M1 (col N1 Y u) = _
    unfold qx
    rw [ite_eq_left ⟨by linarith, by linarith⟩]
  · refine .inr (.inr (.inr ⟨h, ?_⟩))
    show qx N1 M1 (col N1 Y u) = _ ∨ qx N1 M1 (col N1 Y u) = _
    unfold qx
    split_ifs
    exacts [.inr rfl, .inl rfl]

theorem signsP (hg : Good N1 Y) {c : Ix0} (hc : c.Ok N1 M1 Y.card) {t : ℕ} (ht : t < nn N1 Y) (r : ℕ) :
    ((capP N1 M1 Y c).F (col N1 Y t) r < 0 → HolP N1 M1 Y.card (fun u => qx N1 M1 (col N1 Y u)) t (xi (col N1 Y t)) r c) ∧
    ((capP N1 M1 Y c).F (col N1 Y t) r ≤ 0 → NonP N1 M1 Y.card (fun u => qx N1 M1 (col N1 Y u)) t (xi (col N1 Y t)) r c) := by
  cases c with
  | cdom u s =>
    simp only [Ix0.Ok] at hc
    have := sC (f := col N1 Y) (n := nn N1 Y) (fun a b h h' => col_mono hg h h') hc.1 (by simp only [nn]; omega) ht ((qx N1 M1 (col N1 Y u) + (1 + 4 * (s : ℕ) + 2 * (u % 2)) : ℕ) : ℤ) r
    simp only [Int.cast_natCast] at this; exact this
  | _ => exact c0_signs hg hc ht r

variable {k : ℕ} {q : ℕ → ℕ} {t y z : ℤ}

theorem sepP (hq : QS N1 M1 k q) (hc : Cl N1 k t y) {c c' : Ix0} (o : c.Ok N1 M1 k) (o' : c'.Ok N1 M1 k) (h : HolP N1 M1 k q t y z c) (h' : NonP N1 M1 k q t y z c') : c = c' := by
  cases c <;> cases c'
  case cdom.cdom u s u' s' =>
    have a := hq u o.2; have b := hq u' o'.2
    simp only [HolP, NonP, hC, nC] at h h'
    have := s.isLt; have := s'.isLt
    push_cast at h h'
    have e1 : u = u' := by omega
    subst e1
    have e2 : s = s' := Fin.ext (by omega)
    rw [e2]
  case cdom.rdom u s j s' => exfalso; have a := hq u o.2; have p := non_pl hc (c := .rdom j s') h'; have := s.isLt; have := PR_spec N1 M1 j; simp only [HolP, hC, Pl, Cl] at *; push_cast at *; omega
  case cdom.rD u s j => exfalso; have a := hq u o.2; have p := non_pl hc (c := .rD j) h'; have := s.isLt; have := PR_spec N1 M1 j; simp only [HolP, hC, Pl, Cl] at *; push_cast at *; omega
  case cdom.rX u s j => exfalso; have a := hq u o.2; have p := non_pl hc (c := .rX j) h'; have := s.isLt; have := PR_spec N1 M1 j; simp only [HolP, hC, Pl, Cl] at *; push_cast at *; omega
  case cdom.cD u s j => exfalso; have a := hq u o.2; have p := non_pl hc (c := .cD j) h'; have := s.isLt; have := PC_spec N1 M1 j; simp only [HolP, hC, Pl, Cl] at *; push_cast at *; omega
  case cdom.cX u s j => exfalso; have a := hq u o.2; have p := non_pl hc (c := .cX j) h'; have := s.isLt; have := PC_spec N1 M1 j; simp only [HolP, hC, Pl, Cl] at *; push_cast at *; omega
  case cdom.L1 u s => exfalso; have a := hq u o.2; have p := non_pl hc (c := .L1) h'; have := s.isLt; simp only [HolP, hC, Pl, Cl] at *; push_cast at *; omega
  case cdom.L2 u s => exfalso; have a := hq u o.2; have p := non_pl hc (c := .L2) h'; have := s.isLt; simp only [HolP, hC, Pl, Cl] at *; push_cast at *; omega
  case cdom.L3 u s => exfalso; have a := hq u o.2; have p := non_pl hc (c := .L3) h'; have := s.isLt; simp only [HolP, hC, Pl, Cl] at *; push_cast at *; omega
  case rdom.cdom j s' u s => exfalso; have a := hq u o'.2; have p := non_pl hc (hol_non (c := .rdom j s') h); have := s.isLt; have := PR_spec N1 M1 j; simp only [NonP, nC, Pl, Cl] at *; push_cast at *; omega
  case rD.cdom j u s => exfalso; have a := hq u o'.2; have p := non_pl hc (hol_non (c := .rD j) h); have := s.isLt; have := PR_spec N1 M1 j; simp only [NonP, nC, Pl, Cl] at *; push_cast at *; omega
  case rX.cdom j u s => exfalso; have a := hq u o'.2; have p := non_pl hc (hol_non (c := .rX j) h); have := s.isLt; have := PR_spec N1 M1 j; simp only [NonP, nC, Pl, Cl] at *; push_cast at *; omega
  case cD.cdom j u s => exfalso; have a := hq u o'.2; have p := non_pl hc (hol_non (c := .cD j) h); have := s.isLt; have := PC_spec N1 M1 j; simp only [NonP, nC, Pl, Cl] at *; push_cast at *; omega
  case cX.cdom j u s => exfalso; have a := hq u o'.2; have p := non_pl hc (hol_non (c := .cX j) h); have := s.isLt; have := PC_spec N1 M1 j; simp only [NonP, nC, Pl, Cl] at *; push_cast at *; omega
  case L1.cdom u s => exfalso; have a := hq u o'.2; have p := non_pl hc (hol_non (c := .L1) h); have := s.isLt; simp only [NonP, nC, Pl, Cl] at *; push_cast at *; omega
  case L2.cdom u s => exfalso; have a := hq u o'.2; have p := non_pl hc (hol_non (c := .L2) h); have := s.isLt; simp only [NonP, nC, Pl, Cl] at *; push_cast at *; omega
  case L3.cdom u s => exfalso; have a := hq u o'.2; have p := non_pl hc (hol_non (c := .L3) h); have := s.isLt; simp only [NonP, nC, Pl, Cl] at *; push_cast at *; omega
  all_goals (simp only [HolP, NonP] at h h'; exact sep0 hc h h')

theorem outP (hq : QS N1 M1 k q) (hc : Cl N1 k t y) {c : Ix0} (o : c.Ok N1 M1 k) (h : NonP N1 M1 k q t y z c) : 2 * (N1 : ℤ) ≤ y ∨ (M1 : ℤ) ≤ z := by
  cases c with
  | cdom u s => right; have a := hq u o.2; simp only [NonP, nC] at h; push_cast at h; omega
  | rdom j s => exact non_out hc (c := .rdom j s) h
  | rD j => exact non_out hc (c := .rD j) h
  | rX j => exact non_out hc (c := .rX j) h
  | cD j => exact non_out hc (c := .cD j) h
  | cX j => exact non_out hc (c := .cX j) h
  | L1 => exact non_out hc (c := .L1) h
  | L2 => exact non_out hc (c := .L2) h
  | L3 => exact non_out hc (c := .L3) h

/-- no hole cell in the first or last column or row -/
theorem edgeP (h1 : 1 ≤ N1) (hc : Cl N1 k t y) (h0 : t = 0 → y = 0) (hq : QS N1 M1 k q) {c : Ix0} (o : c.Ok N1 M1 k) (h : HolP N1 M1 k q t y z c) :
    t ≠ 0 ∧ t ≠ N1 + k + 100 ∧ z ≠ 0 ∧ z ≠ M1 + 100 := by
  have b : t = 0 ∨ t ≠ 0 := by omega
  cases c with
  | cdom u s => have a := hq u o.2; have o1 := o.1; have o2 := o.2; have := s.isLt; simp only [HolP, hC] at h; push_cast at h; omega
  | rdom j s => have o1 := o.1; have o2 := o.2; have := PR_spec N1 M1 j; have := s.isLt; simp only [HolP, Hol, hD, Cl] at h hc; push_cast at h; omega
  | rD j => have o1 := o.1; have o2 := o.2; have := PR_spec N1 M1 j; simp only [HolP, Hol, hD', Cl] at h hc; push_cast at h; omega
  | rX j => have o1 := o.1; have o2 := o.2; have := PR_spec N1 M1 j; simp only [HolP, Hol, hX', Cl] at h hc; push_cast at h; omega
  | cD i => have o1 := o.1; have o2 := o.2; have := PC_spec N1 M1 i; simp only [HolP, Hol, hD, Cl] at h hc; push_cast at h; omega
  | cX i => have o1 := o.1; have o2 := o.2; have := PC_spec N1 M1 i; simp only [HolP, Hol, hX, Cl] at h hc; push_cast at h; omega
  | L1 => simp only [HolP, Hol, bx, Cl] at h hc; omega
  | L2 => simp only [HolP, Hol, bx, Cl] at h hc; omega
  | L3 => simp only [HolP, Hol, bx, Cl] at h hc; omega

end

end PT4.PapForm
