/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

## Hand proof

This is the short proof of Lemma 3.2.

Give the cell (i, j) the residue i - 5j modulo n. Table 3.2 lists the caps by the residue of their centre cell. The hole of a cap consists of its centre cell or of the centre cell and some neighbours. So the residue of each cell of a hole is the residue of the centre plus a small offset.

1. Representatives. The holes of the caps of the types X, X', D, D' have the eighteen residues -5, -1, 0, 1, 5, 3, 7, 8, 9, 13, 19, 20, 22, 23, 11, 16, 26, 31. Call this set S. The caps O(i, j) with (i, j) in T have one hole cell each, and its residue has an odd representative r with 37 <= r <= n - 11. So each hole cell has a representative in the interval from -5 to n - 11. The width of this interval is n - 6.

2. Differences are literal. Let two representatives x, y satisfy y = x + t modulo n with -5 <= t <= 5. Then |y - x - t| <= (n - 6) + 5 < n, so y = x + t as integers.

3. The residue determines the cap. For each representative the table gives one type of cap and one offset of the cell in its hole (the eighteen values are checked one by one; all representatives from 37 on belong to the type O with the offset 0). The cell and the offset give the centre of the cap. So a hole cell determines its cap. This settles equal cells.

4. Adjacent cells. The residues of two adjacent cells differ by 1 (one step to the right) or by 5 (one step down), up to the order of the two cells. The representatives of the cells of T are odd and at least 37 = 31 + 6. So two of them do not differ by 1 or 5, and one of them does not differ by 1 or 5 from an element of S. So both representatives lie in S. In S, the elements x with x + 1 in S are -1, 0, 7, 8, 19, 22, and the elements x with x + 5 in S are -5, 0, 3, 8, 11, 26.

5. In each of these twelve cases the table gives the same type for x and for the second residue, and the offset of the second cell is the offset of the first cell plus the step from the first cell to the second. So the two cells give the same centre, and the caps are equal.

## Fidelity statement

The printed statement (Lemma 3.2):

If two cells are equal or adjacent and each of them lies in the hole of a cap in $\mathcal C$, then it is the same cap.

The Lean statement and all differences:

- `lem_samecap_short` has the statement of `UniquePolytopes.lem_samecap`, word for word. The last line of this file checks this.
- `n` is at least 42 and prime to 5, as in Section 3. The set T of the paper is `S`, and `Allowed S` is the condition of the paper on T: each residue i - 5j has an odd representative from 37 to n - 11.
- A cell is a pair of residues modulo n. "Adjacent" is `Adj`: one coordinate is equal and the other one differs by 1 modulo n.
- "The cell s lies in the hole of the cap w" is `phi s w < 0`. A cap is given as its point of `R^4`, and "the same cap" says that the two points are equal.
- The hypothesis `_h5` (n is prime to 5) is a part of the setting. The proof does not use it.
- AI reader verdict: SAME.

## Results used

Facts from other parts of the library: the description of the holes (Table 3.1, Lemma 3.1), the residue of a shifted cell, and the fact that two integers that are equal modulo n are equal if their distance is less than n.
-/

namespace ShortProofs.SameCap

open Module
open PT4.Cap (Cl Kind shift)
open PT4.Lnk (capPt Allowed)
open PT4.Lnk.Res (cls rc cls_shift)
open PT4.PapForm (phi CapSet Adj phi_neg_iff)

variable {n : ℕ}

private def fixedResidues : List ℤ :=
  [-5, -1, 0, 1, 5, 3, 7, 8, 9, 13, 19, 20, 22, 23, 11, 16, 26, 31]

private def admissible (n : ℕ) (x : ℤ) : Prop :=
  x ∈ fixedResidues ∨ (37 ≤ x ∧ x + 11 ≤ (n : ℤ) ∧ x % 2 = 1)

private theorem fixedBounds : ∀ x ∈ fixedResidues, -5 ≤ x ∧ x ≤ 31 := by
  decide +kernel

private theorem bounds (hn : 42 ≤ n) {x : ℤ} (hx : admissible n x) :
    -5 ≤ x ∧ x ≤ (n : ℤ) - 11 := by
  rcases hx with hx | hx
  · have := fixedBounds x hx
    omega
  · omega

private theorem literal (hn : 42 ≤ n) {x y t : ℤ}
    (hx : admissible n x) (hy : admissible n y) (ht : -5 ≤ t ∧ t ≤ 5)
    (he : (y : ZMod n) = ((x + t : ℤ) : ZMod n)) : y = x + t := by
  have bx := bounds hn hx
  have byUpper := bounds hn hy
  exact PT4.Cap.Comb.eq_of_cast he (by omega) (by omega)

-- Inverse table on admissible residues. The final default is immaterial.
private def entry (x : ℤ) : Kind × ℤ × ℤ :=
  if 37 ≤ x then (.O, 0, 0)
  else if x = -5 then (.X, 0, 1)
  else if x = -1 then (.X, -1, 0)
  else if x = 0 then (.X, 0, 0)
  else if x = 1 then (.X, 1, 0)
  else if x = 5 then (.X, 0, -1)
  else if x = 3 then (.X', 0, 1)
  else if x = 7 then (.X', -1, 0)
  else if x = 8 then (.X', 0, 0)
  else if x = 9 then (.X', 1, 0)
  else if x = 13 then (.X', 0, -1)
  else if x = 19 ∨ x = 22 then (.D, 0, 0)
  else if x = 20 ∨ x = 23 then (.D, 1, 0)
  else if x = 11 ∨ x = 26 then (.D', 0, 1)
  else if x = 16 ∨ x = 31 then (.D', 0, 0)
  else (.O, 0, 0)

private noncomputable def recover (s : Cl n) (p : Kind × ℤ × ℤ) : Fin 4 → ℝ :=
  capPt p.1 (s.1 - (p.2.1 : ZMod n), s.2 - (p.2.2 : ZMod n))

private def described (s : Cl n) (w : Fin 4 → ℝ) : Prop :=
  ∃ x : ℤ, admissible n x ∧ cls s = (x : ZMod n) ∧ w = recover s (entry x)

private theorem fixedRow [NeZero n] (hn : 42 ≤ n) {s : Cl n} {w : Fin 4 → ℝ}
    (h : phi s w < 0) (k : Kind) (c : Cl n) (r : ℤ)
    (hw : w = capPt k c) (hr : cls c = (r : ZMod n))
    (ht : ∀ e ∈ k.hole, r + rc e ∈ fixedResidues ∧ entry (r + rc e) = (k, e)) :
    described s w := by
  subst w
  obtain ⟨e, he, hs⟩ := (phi_neg_iff (by omega) k c s).mp h
  obtain ⟨ha, hb⟩ := ht e he
  refine ⟨r + rc e, Or.inl ha, ?_, ?_⟩
  · rw [hs, cls_shift, hr, Int.cast_add]
  · rw [hs, hb]
    simp [recover, shift]

private theorem describe (hn : 42 ≤ n) {S : Finset (Cl n)} (hS : Allowed S)
    {s : Cl n} {w : Fin 4 → ℝ} (hw : w ∈ CapSet S) (h : phi s w < 0) :
    described s w := by
  have : NeZero n := ⟨by omega⟩
  rcases hw with ⟨i, j, ⟨a, b⟩ | ⟨a, b⟩ | ⟨a | a, b⟩ | ⟨a | a, b⟩ | ⟨a, b⟩⟩
  · exact fixedRow hn h .X (i, j) 0 b (by simpa [cls] using a) (by decide +kernel)
  · exact fixedRow hn h .X' (i, j) 8 b (by simpa [cls] using a) (by decide +kernel)
  · exact fixedRow hn h .D (i, j) 19 b (by simpa [cls] using a) (by decide +kernel)
  · exact fixedRow hn h .D (i, j) 22 b (by simpa [cls] using a) (by decide +kernel)
  · exact fixedRow hn h .D' (i, j) 16 b (by simpa [cls] using a) (by decide +kernel)
  · exact fixedRow hn h .D' (i, j) 31 b (by simpa [cls] using a) (by decide +kernel)
  · obtain ⟨r, ⟨m, hm⟩, lo, hi, hr⟩ := hS (i, j) a
    subst w
    obtain ⟨e, he, hs⟩ := (phi_neg_iff (by omega) .O (i, j) s).mp h
    simp only [Kind.hole, List.mem_singleton] at he
    subst e
    have h37 : 37 ≤ (r : ℤ) := by omega
    refine ⟨(r : ℤ), Or.inr ⟨h37, by omega, by omega⟩, ?_, ?_⟩
    · rw [hs]
      simpa [cls, shift] using hr
    · rw [hs, entry, if_pos h37]
      simp [recover, shift]

private theorem fixedPair {x y : ℤ} (hx : admissible n x) (hy : admissible n y)
    (h : y = x + 1 ∨ y = x + 5) : x ∈ fixedResidues ∧ y ∈ fixedResidues := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact ⟨hx, hy⟩
  · have := fixedBounds x hx
    omega
  · have := fixedBounds y hy
    omega
  · omega

private def advance (p : Kind × ℤ × ℤ) (d : ℤ × ℤ) : Kind × ℤ × ℤ :=
  (p.1, p.2.1 + d.1, p.2.2 + d.2)

private def rightStarts : List ℤ := [-1, 0, 7, 8, 19, 22]
private def downStarts : List ℤ := [-5, 0, 3, 8, 11, 26]

private theorem rightIntersection :
    ∀ x ∈ fixedResidues, x + 1 ∈ fixedResidues ↔ x ∈ rightStarts := by
  decide +kernel

private theorem downIntersection :
    ∀ x ∈ fixedResidues, x + 5 ∈ fixedResidues ↔ x ∈ downStarts := by
  decide +kernel

private theorem rightOffsets :
    ∀ x ∈ rightStarts, entry (x + 1) = advance (entry x) (1, 0) := by
  decide +kernel

private theorem downOffsets :
    ∀ x ∈ downStarts, entry (x + 5) = advance (entry x) (0, -1) := by
  decide +kernel

private theorem recoverAdvance (s : Cl n) (p : Kind × ℤ × ℤ) (d : ℤ × ℤ) :
    recover (shift s d) (advance p d) = recover s p := by
  unfold recover advance
  apply congrArg (capPt p.1)
  apply Prod.ext <;> simp only [shift, Int.cast_add] <;> ring

private theorem forward (hn : 42 ≤ n) {s s' : Cl n} {w w' : Fin 4 → ℝ}
    (h : described s w) (h' : described s' w') (d : ℤ × ℤ)
    (hd : d = (0, 0) ∨ d = (1, 0) ∨ d = (0, -1)) (hs : s' = shift s d) :
    w = w' := by
  obtain ⟨x, hx, cx, wx⟩ := h
  obtain ⟨y, hy, cy, wy⟩ := h'
  have ht : -5 ≤ rc d ∧ rc d ≤ 5 := by
    rcases hd with rfl | rfl | rfl <;> decide +kernel
  have he : y = x + rc d := literal hn hx hy ht (by
    rw [← cy, hs, cls_shift, cx, Int.cast_add])
  have move : entry y = advance (entry x) d := by
    rcases hd with rfl | rfl | rfl
    · have e : y = x := by simpa [rc] using he
      simp [e, advance]
    · have e : y = x + 1 := by simpa [rc] using he
      obtain ⟨a, b⟩ := fixedPair hx hy (Or.inl e)
      rw [e] at b ⊢
      exact rightOffsets x ((rightIntersection x a).mp b)
    · have e : y = x + 5 := by simpa [rc] using he
      obtain ⟨a, b⟩ := fixedPair hx hy (Or.inr e)
      rw [e] at b ⊢
      exact downOffsets x ((downIntersection x a).mp b)
  rw [wx, wy, hs, move, recoverAdvance]

theorem lem_samecap_short (hn : 42 ≤ n) (_h5 : n.Coprime 5) (S : Finset (Cl n)) (hS : Allowed S) {w w' : Fin 4 → ℝ} (hw : w ∈ CapSet S) (hw' : w' ∈ CapSet S)
    {s s' : Cl n} (hs : s = s' ∨ Adj s s') (h : phi s w < 0) (h' : phi s' w' < 0) : w = w' := by
  have a := describe hn hS hw h
  have b := describe hn hS hw' h'
  rcases hs with hs | ⟨hr, ht | ht⟩ | ⟨ht, hr | hr⟩
  · exact forward hn a b (0, 0) (Or.inl rfl) (by simp [shift, hs])
  · apply forward hn a b (1, 0) (Or.inr (Or.inl rfl))
    apply Prod.ext <;> simp only [shift, ht, hr, Int.cast_one, Int.cast_zero] <;> ring
  · symm
    apply forward hn b a (1, 0) (Or.inr (Or.inl rfl))
    apply Prod.ext <;> simp only [shift, ht, hr, Int.cast_one, Int.cast_zero] <;> ring
  · symm
    apply forward hn b a (0, -1) (Or.inr (Or.inr rfl))
    apply Prod.ext <;> simp only [shift, ht, hr, Int.cast_neg, Int.cast_one, Int.cast_zero] <;> ring
  · apply forward hn a b (0, -1) (Or.inr (Or.inr rfl))
    apply Prod.ext <;> simp only [shift, ht, hr, Int.cast_neg, Int.cast_one, Int.cast_zero] <;> ring

end ShortProofs.SameCap

/-! Lean checks here that this is the statement of the theorem of `Statements.lean`, word for word. -/

example : type_of% @UniquePolytopes.lem_samecap := @ShortProofs.SameCap.lem_samecap_short
