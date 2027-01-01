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
# Section 3: the facts (P2), (P3), (P4) on the open cells and the caps

## Hand proof

`rim_open` is (P1): a rim cell of a cap of C lies in no hole of a cap of C (library, `bd_valid`).

`hole_near`. By Lemma 3.1 the hole of a cap at the place (i,j) lies in the columns i-1, i, i+1 and in the rows j-1, j, j+1.

`open_in_four`. Suppose that the four cells (t,r), (t,r+1), (t,r+2), (t,r+3) are all not open. Each lies in the hole of a cap of C. Two consecutive ones are adjacent, so by Lemma 3.2 it is one cap for all four. By `hole_near` the rows r and r+3
are both among j-1, j, j+1. So 3 is equal modulo n to a number from -2 to 2. This is false for n ≥ 42. The rows are the same with the coordinates exchanged.

`fact_P2`. Let O be the set of the open cells of one column. By `open_in_four` each row index r is o, o-1, o-2 or o-3 for some o in O. So n ≤ 4|O|, and |O| ≥ 42/4 > 3.

`fact_P3`. The place (i,j) has a cap D if i - 5j is 19 or 22, a cap X if it is 0, a cap D' if it is 16 or 31, and a cap X' if it is 8. Since 5 is invertible modulo n, for each i and each residue b there is j with i - 5j = b. For a row j take
i = 5j + 19: the places (i,j) and (i+3,j) have the residues 19 and 22. For a column i take j with i - 5j = 31: the place (i,j+3) has the residue 31 - 15 = 16.

`fact_P4`. By (P3) the column i has a cap D(i,j) in C. The cells (i,j+1), (i+1,j+1) are in its rim, so they are open by (P1). For the row j take the cap D'(i,j) and its rim cells (i+1,j), (i+1,j+1).

## Fidelity statement

Printed (Section 3):

(P2) "Each column and each row has at least three open cells. By Lemma 3.2, every run of consecutive cells of a column that are not open lies in one hole, and so it has at most three cells. Hence at least n/4 cells of the column are open. The rows are similar."

(P3) "For each i there are caps D(i,·) and X(i,·) in C. For each j there is an i such that D(i,j) and D(i+3,j) are in C. The same holds for D',X' with the coordinates exchanged."

(P4) "For each i there is a row in which the cells of the columns i and i+1 are both open. The same holds with rows and columns exchanged."

Lean: `n ≥ 42` is prime to 5, `S` is the set T of the text (`Allowed S`: the residues of its cells are odd numbers from 37 to n - 11), `CapSet S` is the set C of the caps as points of ℝ⁴, `capPt k (i,j)` is the cap of the kind k at the place (i,j), and
`Open S s` says that no cap of C is negative at the cell s. `fact_P2` has both the bound 3 and the bound n/4, written as n ≤ 4|O|. `open_in_four` is "at most three consecutive cells are not open". `fact_P3` needs only that n is prime to 5.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `fact_P2` : SAME. The printed reason, that a run of cells that are not open lies in one hole, is in the hand proof and is not a clause.
* `open_in_four` : SAME, for "at most three cells".
* `fact_P3` : STRONGER: only n prime to 5 is needed.
* `fact_P4` : SAME.
-/

namespace UniquePolytopes.Text

open PT4.Cap (Cl Kind)
open PT4.Lnk (capPt Allowed)
open PT4.PapForm (phi CapSet Open Adj)

variable {n : ℕ} {S : Finset (Cl n)}

/-- (P1): a rim cell of a cap of C is open. -/
theorem rim_open (hn : 42 ≤ n) (hS : Allowed S) {w : Fin 4 → ℝ} (hw : w ∈ CapSet S) {s : Cl n} (h : phi s w = 0) : Open S s := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨c, rfl⟩ := (PT4.PapForm.capSet_iff S w).1 hw
  exact (PT4.PapForm.open_iff (by omega) s).2
    (PT4.Lnk.bd_valid hn _ (PT4.Lnk.good_of_allowed hS) c s ((PL.U1.phi_zero_iff' (by omega) _ _ _).1 h))

/-- The hole of a cap at the place (i,j) lies in the columns i-1, i, i+1 and in the rows j-1, j, j+1. -/
theorem hole_near (hn : 42 ≤ n) (h5 : n.Coprime 5) {w : Fin 4 → ℝ} (hw : w ∈ CapSet S) : ∃ i j : ZMod n, ∀ s, phi s w < 0 →
    (s.1 = i - 1 ∨ s.1 = i ∨ s.1 = i + 1) ∧ (s.2 = j - 1 ∨ s.2 = j ∨ s.2 = j + 1) := by
  obtain ⟨i, j, h⟩ := hw
  obtain ⟨hD, hD', hX, hX', hO⟩ := UniquePolytopes.lem_holes hn h5 i j
  refine ⟨i, j, fun s hs => ?_⟩
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · have q := (Set.ext_iff.1 hX.1 s).1 hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at q
    rcases q with rfl | rfl | rfl | rfl | rfl <;> simp
  · have q := (Set.ext_iff.1 hX'.1 s).1 hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at q
    rcases q with rfl | rfl | rfl | rfl | rfl <;> simp
  · have q := (Set.ext_iff.1 hD.1 s).1 hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at q
    rcases q with rfl | rfl <;> simp
  · have q := (Set.ext_iff.1 hD'.1 s).1 hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at q
    rcases q with rfl | rfl <;> simp
  · have q := (Set.ext_iff.1 hO.1 s).1 hs
    simp only [Set.mem_singleton_iff] at q
    rcases q with rfl; simp

/-- r and r + 3 are not both among j-1, j, j+1. -/
theorem not_near (hn : 42 ≤ n) {r j : ZMod n} (h : r = j - 1 ∨ r = j ∨ r = j + 1) (h' : r + 3 = j - 1 ∨ r + 3 = j ∨ r + 3 = j + 1) : False := by
  have n1 : (1 : ZMod n) ≠ 0 := by simpa using PT4.Lnk.nz (n := n) (by omega) 1 (by norm_num) (by norm_num)
  have n2 : (2 : ZMod n) ≠ 0 := by simpa using PT4.Lnk.nz (n := n) (by omega) 2 (by norm_num) (by norm_num)
  have n3 : (3 : ZMod n) ≠ 0 := by simpa using PT4.Lnk.nz (n := n) (by omega) 3 (by norm_num) (by norm_num)
  have n4 : (4 : ZMod n) ≠ 0 := by simpa using PT4.Lnk.nz (n := n) (by omega) 4 (by norm_num) (by norm_num)
  have n5 : (5 : ZMod n) ≠ 0 := by simpa using PT4.Lnk.nz (n := n) (by omega) 5 (by norm_num) (by norm_num)
  rcases h with h | h | h <;> rcases h' with h' | h' | h'
  · exact n3 (by linear_combination h' - h)
  · exact n2 (by linear_combination h' - h)
  · exact n1 (by linear_combination h' - h)
  · exact n4 (by linear_combination h' - h)
  · exact n3 (by linear_combination h' - h)
  · exact n2 (by linear_combination h' - h)
  · exact n5 (by linear_combination h' - h)
  · exact n4 (by linear_combination h' - h)
  · exact n3 (by linear_combination h' - h)

/-- **(P2), the reason.** Of four consecutive cells of a column or of a row at least one is open. -/
theorem open_in_four (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) (t r : ZMod n) :
    (Open S (t, r) ∨ Open S (t, r + 1) ∨ Open S (t, r + 2) ∨ Open S (t, r + 3)) ∧
    (Open S (t, r) ∨ Open S (t + 1, r) ∨ Open S (t + 2, r) ∨ Open S (t + 3, r)) := by
  have hole : ∀ s : Cl n, ¬ Open S s → ∃ w ∈ CapSet S, phi s w < 0 := fun s h => by
    by_contra q
    exact h fun w hw p => q ⟨w, hw, p⟩
  constructor <;> by_contra h <;> simp only [not_or] at h <;> obtain ⟨h0, h1, h2, h3⟩ := h <;>
    obtain ⟨w0, m0, p0⟩ := hole _ h0 <;> obtain ⟨w1, m1, p1⟩ := hole _ h1 <;> obtain ⟨w2, m2, p2⟩ := hole _ h2 <;>
    obtain ⟨w3, m3, p3⟩ := hole _ h3
  · have e0 := UniquePolytopes.lem_samecap hn h5 S hS m0 m1 (s := (t, r)) (s' := (t, r + 1)) (.inr (.inr ⟨rfl, .inl rfl⟩)) p0 p1
    have e1 := UniquePolytopes.lem_samecap hn h5 S hS m1 m2 (s := (t, r + 1)) (s' := (t, r + 2)) (.inr (.inr ⟨rfl, .inl (show r + 2 = r + 1 + 1 by ring)⟩)) p1 p2
    have e2 := UniquePolytopes.lem_samecap hn h5 S hS m2 m3 (s := (t, r + 2)) (s' := (t, r + 3)) (.inr (.inr ⟨rfl, .inl (show r + 3 = r + 2 + 1 by ring)⟩)) p2 p3
    subst e0 e1 e2
    obtain ⟨i, j, q⟩ := hole_near hn h5 m0
    exact not_near hn (q _ p0).2 (q _ p3).2
  · have e0 := UniquePolytopes.lem_samecap hn h5 S hS m0 m1 (s := (t, r)) (s' := (t + 1, r)) (.inr (.inl ⟨rfl, .inl rfl⟩)) p0 p1
    have e1 := UniquePolytopes.lem_samecap hn h5 S hS m1 m2 (s := (t + 1, r)) (s' := (t + 2, r)) (.inr (.inl ⟨rfl, .inl (show t + 2 = t + 1 + 1 by ring)⟩)) p1 p2
    have e2 := UniquePolytopes.lem_samecap hn h5 S hS m2 m3 (s := (t + 2, r)) (s' := (t + 3, r)) (.inr (.inl ⟨rfl, .inl (show t + 3 = t + 2 + 1 by ring)⟩)) p2 p3
    subst e0 e1 e2
    obtain ⟨i, j, q⟩ := hole_near hn h5 m0
    exact not_near hn (q _ p0).1 (q _ p3).1

theorem quarter [NeZero n] {O : Set (ZMod n)} (h : ∀ r, r ∈ O ∨ r + 1 ∈ O ∨ r + 2 ∈ O ∨ r + 3 ∈ O) : n ≤ 4 * O.ncard := by
  have im : ∀ a : ZMod n, ((fun o => o - a) '' O).ncard ≤ O.ncard := fun a => Set.ncard_image_le (Set.toFinite _)
  have sub : (Set.univ : Set (ZMod n)) ⊆ (O ∪ (fun o => o - 1) '' O) ∪ ((fun o => o - 2) '' O ∪ (fun o => o - 3) '' O) := by
    intro r _
    rcases h r with h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨_, h, by ring⟩)
    · exact .inr (.inl ⟨_, h, by ring⟩)
    · exact .inr (.inr ⟨_, h, by ring⟩)
  have c := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_zmod] at c
  have c1 := Set.ncard_union_le (O ∪ (fun o => o - 1) '' O) ((fun o => o - 2) '' O ∪ (fun o => o - 3) '' O)
  have c2 := Set.ncard_union_le O ((fun o => o - 1) '' O)
  have c3 := Set.ncard_union_le ((fun o => o - 2) '' O) ((fun o => o - 3) '' O)
  have := im 1; have := im 2; have := im 3
  omega

/-- **(P2)** Each column and each row has at least three open cells; at least n/4 cells of it are open. -/
theorem fact_P2 (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) :
    (∀ t : ZMod n, 3 ≤ {r | Open S (t, r)}.ncard ∧ n ≤ 4 * {r | Open S (t, r)}.ncard) ∧
    ∀ r : ZMod n, 3 ≤ {t | Open S (t, r)}.ncard ∧ n ≤ 4 * {t | Open S (t, r)}.ncard := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro t
    have := quarter (O := {r | Open S (t, r)}) fun r => (open_in_four hn h5 hS t r).1
    omega
  · intro r
    have := quarter (O := {t | Open S (t, r)}) fun t => (open_in_four hn h5 hS t r).2
    omega

/-- **(P3)** The caps of C in each column and in each row. -/
theorem fact_P3 (h5 : n.Coprime 5) (S : Finset (Cl n)) :
    ((∀ i : ZMod n, (∃ j, capPt .D (i, j) ∈ CapSet S) ∧ ∃ j, capPt .X (i, j) ∈ CapSet S) ∧
      ∀ j : ZMod n, ∃ i, capPt .D (i, j) ∈ CapSet S ∧ capPt .D (i + 3, j) ∈ CapSet S) ∧
    (∀ j : ZMod n, (∃ i, capPt .D' (i, j) ∈ CapSet S) ∧ ∃ i, capPt .X' (i, j) ∈ CapSet S) ∧
      ∀ i : ZMod n, ∃ j, capPt .D' (i, j) ∈ CapSet S ∧ capPt .D' (i, j + 3) ∈ CapSet S := by
  have col := PT4.Lnk.col (PT4.Lnk.unit5 h5)
  refine ⟨⟨fun i => ⟨?_, ?_⟩, fun j => ⟨5 * j + 19, ?_, ?_⟩⟩, fun j => ⟨⟨5 * j + 16, ?_⟩, 5 * j + 8, ?_⟩, fun i => ?_⟩
  · obtain ⟨j, hj⟩ := col 19 i
    exact ⟨j, i, j, .inr (.inr (.inl ⟨.inl (by rw [hj]; push_cast; ring), rfl⟩))⟩
  · obtain ⟨j, hj⟩ := col 0 i
    exact ⟨j, i, j, .inl ⟨by rw [hj]; push_cast; ring, rfl⟩⟩
  · exact ⟨_, _, .inr (.inr (.inl ⟨.inl (by ring), rfl⟩))⟩
  · exact ⟨_, _, .inr (.inr (.inl ⟨.inr (by ring), rfl⟩))⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inl ⟨.inl (by ring), rfl⟩)))⟩
  · exact ⟨_, _, .inr (.inl ⟨by ring, rfl⟩)⟩
  · obtain ⟨j, hj⟩ := col 31 i
    exact ⟨j, ⟨_, _, .inr (.inr (.inr (.inl ⟨.inr (by rw [hj]; push_cast; ring), rfl⟩)))⟩,
      ⟨_, _, .inr (.inr (.inr (.inl ⟨.inl (by rw [hj]; push_cast; ring), rfl⟩)))⟩⟩

/-- **(P4)** For each i there is a row in which the cells of the columns i and i+1 are open, and the same with rows and columns exchanged. -/
theorem fact_P4 (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) :
    (∀ i : ZMod n, ∃ r, Open S (i, r) ∧ Open S (i + 1, r)) ∧ ∀ j : ZMod n, ∃ t, Open S (t, j) ∧ Open S (t, j + 1) := by
  obtain ⟨⟨hD, -⟩, hD', -⟩ := fact_P3 h5 S
  constructor
  · intro i
    obtain ⟨j, hj⟩ := (hD i).1
    have rim := (UniquePolytopes.lem_holes hn h5 i j).1.2
    exact ⟨j + 1, rim_open hn hS hj ((Set.ext_iff.1 rim (i, j + 1)).2 (by simp)), rim_open hn hS hj ((Set.ext_iff.1 rim (i + 1, j + 1)).2 (by simp))⟩
  · intro j
    obtain ⟨i, hi⟩ := (hD' j).1
    have rim := (UniquePolytopes.lem_holes hn h5 i j).2.1.2
    exact ⟨i + 1, rim_open hn hS hi ((Set.ext_iff.1 rim (i + 1, j)).2 (by simp)), rim_open hn hS hi ((Set.ext_iff.1 rim (i + 1, j + 1)).2 (by simp))⟩

end UniquePolytopes.Text

#print axioms UniquePolytopes.Text.open_in_four
#print axioms UniquePolytopes.Text.fact_P2
#print axioms UniquePolytopes.Text.fact_P3
#print axioms UniquePolytopes.Text.fact_P4
