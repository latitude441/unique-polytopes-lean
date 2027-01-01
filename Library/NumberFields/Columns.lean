/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. N1 is a natural number and X a finite set of real numbers. Good says: each x in X satisfies 0 < x < N1 and is not an integer. The columns are the numbers of the set S that consists of X and the integers 0, 1, ..., N1 + 100. Put nn = N1 + |X| + 101. For t < nn, col(t) is the entry number t (from 0) of the list of S in increasing order; for larger t the definition gives 0.

mem_colSet, card_colSet, len. S has the elements stated, and X and the integers are disjoint, so |S| = |X| + N1 + 101 = nn. The sorted list has this length.

col_eq. For t < nn the default value is not used, so col(t) is the entry t of the sorted list.

col_mono, col_mem, col_surj, col_lt_iff, col_inj. The sorted list of a set is strictly increasing, its entries are the elements of the set, and each element occurs. So t < t' gives col(t) < col(t'), each col(t) is a column, and each column is a col(t). The converse of the monotonicity and the injectivity follow, since the indices are linearly ordered.

col_top, col_big. We show col(N1 + |X| + 100 - j) = N1 + 100 - j for j = 0, ..., 100 by induction on j. A column that is >= N1 is an integer <= N1 + 100, because the elements of X are smaller than N1 (big_int). For j = 0: the number N1 + 100 is some col(t). If t were not the last index, the last column would be larger than N1 + 100, so it would be an integer > N1 + 100, which is not a column. For the step: the number N1 + 100 - (j+1) is some col(t), and t is less than N1 + |X| + 100 - j by the case j. If t is not the index just before, then the column at that index is strictly between N1 + 100 - (j+1) and N1 + 100 - j, and it is >= N1, so it is an integer; this is impossible. With q = 100 - j this is col(N1 + |X| + q) = N1 + q for 0 <= q <= 100.

The function xi. For real x put xi(x) = 2 floor(x) if x is an integer and 2 floor(x) + 1 if not. lt_iff_xi: x < i is the same as floor(x) < i, and for integers this is the same as 2 floor(x) + e < 2i with e = 0 or 1. le_iff_xi: if x is an integer, both sides say floor(x) <= i. If x is not an integer, then x <= i is the same as x < i, that is floor(x) + 1 <= i, and this is the same as 2 floor(x) + 1 <= 2i. xi_int is the definition.

col_cases. Let t < nn. If t < N1 + |X|, then col(t) < col(N1 + |X|) = N1 by col_mono and col_big, so xi(col(t)) < 2 N1 by lt_iff_xi. If t = N1 + |X| + q, then q <= 100 and col(t) = N1 + q = t - |X|, an integer, so xi(col(t)) = 2 (t - |X|).

The other results of the file.
The columns of the completion theorem in their order.
X and {0,..,N1+100} are disjoint, because no number of X is an integer. So the sorted list has n = N1 + |X| + 101 entries, it is strictly increasing, and its entries are exactly the columns. The entries from number N1 + |X| on are N1, .., N1+100, because all numbers of X are < N1: go down from the largest entry; between v and v+1, v >= N1, there is no column. `xi x` = 2 floor(x), plus 1 if x is not an integer; for an integer i: x < i exactly if xi x < 2i, x <= i exactly if xi x <= 2i.

Notes on the statements. Statements on `col` for every finite X with 0 < x < N1, x not an integer. No cited theorem, no table.

=== STATEMENTS
* len : Assume Good N1 X (each x in the finite set X satisfies 0 < x < N1 and is not an integer). The increasing list of the elements of X together with the integers 0, ..., N1 + 100 has the length N1 + |X| + 101.
  Reader verdict: FAITHFUL
* col_eq : Assume Good N1 X and t < N1 + |X| + 101. Then col(t) is the entry number t, counted from 0, of the increasing list of the columns.
  Reader verdict: FAITHFUL
* col_mono : Assume Good N1 X. If t < t' and t' < N1 + |X| + 101, then col(t) < col(t').
  Reader verdict: FAITHFUL
* col_mem : Assume Good N1 X and t < N1 + |X| + 101. Then col(t) is in X or is an integer k with 0 <= k <= N1 + 100.
  Reader verdict: FAITHFUL
* col_surj : Assume Good N1 X. If a real number x is in X or is an integer from 0 to N1 + 100, then there is a t < N1 + |X| + 101 with col(t) = x.
  Reader verdict: FAITHFUL
* col_lt_iff : Assume Good N1 X and t, t' < N1 + |X| + 101. Then col(t) < col(t') if and only if t < t'.
  Reader verdict: FAITHFUL
* col_inj : Assume Good N1 X and t, t' < N1 + |X| + 101. If col(t) = col(t'), then t = t'.
  Reader verdict: FAITHFUL
* col_big : Assume Good N1 X and let q be a natural number with q <= 100. Then col(N1 + |X| + q) = N1 + q.
  Reader verdict: FAITHFUL
* lt_iff_xi : For each real x and each integer i: x < i if and only if xi(x) < 2i, where xi(x) = 2 floor(x) if x is an integer and 2 floor(x) + 1 otherwise.
  Reader verdict: FAITHFUL
* le_iff_xi : For each real x and each integer i: x <= i if and only if xi(x) <= 2i.
  Reader verdict: FAITHFUL
* xi_int : For each integer k: xi(k) = 2k.
  Reader verdict: FAITHFUL
* col_cases : Assume Good N1 X and t < N1 + |X| + 101. Then either t < N1 + |X| and xi(col(t)) < 2 N1, or t >= N1 + |X|, xi(col(t)) = 2 (t - |X|) and col(t) = t - |X|, with the differences taken in the integers and in the real numbers.
  Reader verdict: FAITHFUL
* big_int : a column that is >= N1 is an integer
-/

/-! # Number fields: columns

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.Arith

section

variable {N1 : ℕ} {X : Finset ℝ}

/-- condition on X -/
def Good (N1 : ℕ) (X : Finset ℝ) : Prop := ∀ x ∈ X, 0 < x ∧ x < N1 ∧ ∀ k : ℤ, x ≠ k

theorem mem_colSet {x : ℝ} : x ∈ colSet N1 X ↔ x ∈ Cols (N1 + 100) X := by
  simp only [colSet, Cols, Finset.mem_union, Finset.mem_image, Finset.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro (h | ⟨k, h, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, by omega, rfl⟩
  · rintro (h | ⟨k, h, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, by omega, rfl⟩

theorem card_colSet (hX : Good N1 X) : (colSet N1 X).card = nn N1 X := by
  unfold colSet
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  · show X.card + (N1 + 101) = N1 + X.card + 100 + 1
    omega
  · rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h2
    exact (hX _ h1).2.2 k (by norm_cast)

theorem len (hX : Good N1 X) : ((colSet N1 X).sort (· ≤ ·)).length = nn N1 X := by rw [Finset.length_sort, card_colSet hX]

theorem col_eq (hX : Good N1 X) {t : ℕ} (h : t < nn N1 X) : col N1 X t = ((colSet N1 X).sort (· ≤ ·))[t]'(by rw [len hX]; exact h) := by
  unfold col
  exact List.getD_eq_getElem _ _ _

theorem col_mono (hX : Good N1 X) {t t' : ℕ} (h : t < t') (h' : t' < nn N1 X) : col N1 X t < col N1 X t' := by
  rw [col_eq hX (h.trans h'), col_eq hX h']
  exact (Finset.sortedLT_sort (colSet N1 X)).strictMono_get (show (⟨t, by rw [len hX]; omega⟩ : Fin _) < ⟨t', by rw [len hX]; omega⟩ from h)

theorem col_mem (hX : Good N1 X) {t : ℕ} (h : t < nn N1 X) : col N1 X t ∈ Cols (N1 + 100) X := by
  rw [← mem_colSet, col_eq hX h, ← Finset.mem_sort (· ≤ ·)]
  exact List.getElem_mem _

theorem col_surj (hX : Good N1 X) {x : ℝ} (h : x ∈ Cols (N1 + 100) X) : ∃ t, t < nn N1 X ∧ col N1 X t = x := by
  rw [← mem_colSet, ← Finset.mem_sort (· ≤ ·)] at h
  obtain ⟨t, h1, h2⟩ := List.getElem_of_mem h
  rw [len hX] at h1
  exact ⟨t, h1, by rw [col_eq hX h1, h2]⟩

theorem col_lt_iff (hX : Good N1 X) {t t' : ℕ} (h : t < nn N1 X) (h' : t' < nn N1 X) : col N1 X t < col N1 X t' ↔ t < t' := by
  constructor
  · intro a
    by_contra b
    rcases Nat.lt_or_eq_of_le (not_lt.1 b) with c | c
    · exact lt_asymm a (col_mono hX c h)
    · rw [c] at a; exact lt_irrefl _ a
  · exact fun a => col_mono hX a h'

theorem col_inj (hX : Good N1 X) {t t' : ℕ} (h : t < nn N1 X) (h' : t' < nn N1 X) (e : col N1 X t = col N1 X t') : t = t' := by
  rcases Nat.lt_trichotomy t t' with a | a | a
  · exact absurd e (col_mono hX a h').ne
  · exact a
  · exact absurd e.symm (col_mono hX a h).ne

/-- a column that is >= N1 is an integer -/
theorem big_int (hX : Good N1 X) {t : ℕ} (h : t < nn N1 X) (hb : (N1 : ℝ) ≤ col N1 X t) : ∃ k : ℕ, k ≤ N1 + 100 ∧ col N1 X t = k := by
  rcases col_mem hX h with a | a
  · exact absurd (hX _ a).2.1 (not_lt.2 hb)
  · exact a

theorem col_top (hX : Good N1 X) (j : ℕ) (hj : j ≤ 100) : col N1 X (N1 + X.card + 100 - j) = ((N1 + 100 - j : ℕ) : ℝ) := by
  induction j with
  | zero =>
    obtain ⟨t, h1, h2⟩ := col_surj hX (Or.inr ⟨N1 + 100, le_rfl, rfl⟩ : (((N1 + 100 : ℕ) : ℝ)) ∈ Cols (N1 + 100) X)
    have h3 : t ≤ N1 + X.card + 100 := by simp only [nn] at h1; omega
    rcases Nat.lt_or_eq_of_le h3 with h | h
    · exfalso
      have h4 := col_mono hX h (by simp only [nn]; omega)
      rw [h2] at h4
      obtain ⟨k, k1, k2⟩ := big_int hX (t := N1 + X.card + 100) (by simp only [nn]; omega) (by push_cast at h4; linarith)
      rw [k2] at h4
      have : N1 + 100 < k := by exact_mod_cast h4
      omega
    · simpa [h] using h2
  | succ j ih =>
    have ih := ih (by omega)
    obtain ⟨t, h1, h2⟩ := col_surj hX (Or.inr ⟨N1 + 100 - (j + 1), by omega, rfl⟩ : (((N1 + 100 - (j + 1) : ℕ) : ℝ)) ∈ Cols (N1 + 100) X)
    have h3 : t < N1 + X.card + 100 - j := by
      rw [← col_lt_iff hX h1 (by simp only [nn]; omega), h2, ih]
      exact_mod_cast (by omega : N1 + 100 - (j + 1) < N1 + 100 - j)
    rcases Nat.lt_or_eq_of_le (by omega : t ≤ N1 + X.card + 100 - (j + 1)) with h | h
    · exfalso
      have h4 := col_mono hX h (by simp only [nn]; omega)
      have h5 := col_mono hX (by omega : N1 + X.card + 100 - (j + 1) < N1 + X.card + 100 - j) (by simp only [nn]; omega)
      rw [h2] at h4
      rw [ih] at h5
      have h6 : (N1 : ℝ) ≤ ((N1 + 100 - (j + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : N1 ≤ N1 + 100 - (j + 1))
      obtain ⟨k, k1, k2⟩ := big_int hX (t := N1 + X.card + 100 - (j + 1)) (by simp only [nn]; omega) (by linarith)
      rw [k2] at h4 h5
      have h7 : N1 + 100 - (j + 1) < k := by exact_mod_cast h4
      have h8 : k < N1 + 100 - j := by exact_mod_cast h5
      omega
    · rw [← h]; exact h2

/-- the columns N1, .., N1+100 -/
theorem col_big (hX : Good N1 X) (q : ℕ) (hq : q ≤ 100) : col N1 X (N1 + X.card + q) = (N1 : ℝ) + q := by
  have h := col_top hX (100 - q) (by omega)
  rw [show N1 + X.card + 100 - (100 - q) = N1 + X.card + q by omega, show N1 + 100 - (100 - q) = N1 + q by omega] at h
  rw [h]; push_cast; ring

/-! ## Twice the floor -/

open Classical in
/-- 2 floor(x), plus 1 if x is not an integer -/
noncomputable def xi (x : ℝ) : ℤ := 2 * ⌊x⌋ + if x = ⌊x⌋ then 0 else 1

theorem lt_iff_xi (x : ℝ) (i : ℤ) : x < i ↔ xi x < 2 * i := by
  unfold xi
  rw [← Int.floor_lt]
  split_ifs <;> omega

theorem le_iff_xi (x : ℝ) (i : ℤ) : x ≤ i ↔ xi x ≤ 2 * i := by
  unfold xi
  split_ifs with h
  · rw [h, Int.cast_le, Int.floor_intCast]; omega
  · constructor
    · intro a
      have : x < i := lt_of_le_of_ne a (fun e => h (by rw [e, Int.floor_intCast]))
      have := Int.floor_lt.2 this
      omega
    · intro a
      exact (Int.floor_lt.1 (by omega : ⌊x⌋ < i)).le

theorem xi_int (k : ℤ) : xi (k : ℝ) = 2 * k := by simp [xi]

/-- number and place of a column -/
theorem col_cases (hX : Good N1 X) {t : ℕ} (h : t < nn N1 X) :
    (t < N1 + X.card ∧ xi (col N1 X t) < 2 * N1) ∨ (N1 + X.card ≤ t ∧ xi (col N1 X t) = 2 * ((t : ℤ) - X.card) ∧ col N1 X t = (t : ℝ) - X.card) := by
  rcases Nat.lt_or_ge t (N1 + X.card) with a | a
  · left
    refine ⟨a, ?_⟩
    have := col_mono hX a (by simp only [nn]; omega)
    have e := col_big hX 0 (by omega)
    rw [add_zero] at e
    rw [e] at this
    have h2 := (lt_iff_xi (col N1 X t) N1).1 (by push_cast; simpa using this)
    exact h2
  · right
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le a
    have hq : q ≤ 100 := by simp only [nn] at h; omega
    have e := col_big hX q hq
    refine ⟨a, ?_, by rw [e]; push_cast; ring⟩
    have e2 : col N1 X (N1 + X.card + q) = ((N1 + q : ℤ) : ℝ) := by rw [e]; push_cast; ring
    rw [e2, xi_int]; push_cast; ring

end

end PT4.Arith
