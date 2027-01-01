/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridForms.Host

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Table 10.1: the columns and the rows that the caps use.

HAND PROOF. A cap that is `≤ 0` at a cell is at the distance given by its rim (Table 9.1), so a cap of the service for the row `j` uses the columns `p, ..., p+34` and the rows
`j-2, ..., j+2`. If `p = N_1`, then `j` is not in the interval of the rows that is reserved for `p = N_1 + 60`; this gives `z ≤ M_1 + 58` or `z ≥ M_1 + 96`. If `p = N_1 + 60`, then `j` is in
this interval; this gives `M_1 + 55 ≤ z ≤ M_1 + 99`. A cap of the service for the column `x` uses the rows `q, ..., q+34` and only `x`, its two neighbours or the columns at a
distance of at most 2. If `q = M_1 + 60`, then `N_1 - 3 ≤ x ≤ N_1 + 37`, and otherwise `x` is outside. The integers are columns, so a neighbour of a column outside is at
most `N_1 - 2` or at least `N_1 + 36`. The three level caps have fixed centres, and their rims give the last bounds.

FIDELITY. Printed: Table 10.1, "The columns and the rows that the caps use", with the rows "row services, $p=N_1$: $N_1\le x\le N_1+34$, $z\le M_1+58$ or $z\ge M_1+96$; row services,
$p=N_1+60$: $N_1+60\le x\le N_1+94$, $M_1+55\le z\le M_1+99$; column services, $q=M_1$: $x\le N_1-2$ or $x\ge N_1+36$, $M_1\le z\le M_1+34$; column services, $q=M_1+60$: $N_1-5\le x\le N_1+39$,
$M_1+60\le z\le M_1+94$; $L_1$: $N_1+38\le x\le N_1+42$, $M_1+37\le z\le M_1+53$; $L_2$: $N_1+44\le x\le N_1+52$, $M_1+37\le z\le M_1+53$; $L_3$: $N_1+39\le x\le N_1+55$, $M_1+54\le z\le M_1+58$; the caps in
$\cC_1$: $x<N_1$, $z<M_1$".
Lean (`table_10_1`): if a cap of the named kind is `≤ 0` at a cell (a hole cell or a rim cell), then the column and the row of the cell are in the printed bounds. `C0_services`: the set `C₀` is
exactly the union of the row services, the column services and the three level caps. The last row of the table follows from the condition (A1) of an arithmetic system; it is
the theorem `table_10_1_last` (module `HostLastLine`).

Fidelity (verdict of a reader who did not write the file): `table_10_1` WEAKER: lines 1 to 7 of the table agree, and line 8, on the caps in `C_1`, is missing; `table_10_1_last` of the module `HostLastLine` has
it. `C0_services` SAME (true by the definition of `C₀`, as the printed text is).
-/

namespace UniquePolytopes.Text
open PT4.Arith PT4.PapForm
variable {N1 M1 : ℕ} {Y : Finset ℝ}

/-- the caps of the row service of the row `j` -/
def rowService (N1 M1 j : ℕ) : Set Ell := {w |
  (∃ s, s < 3 ∧ w = eD ((pj N1 M1 j + (1 + 4 * s + 2 * (j % 2)) : ℕ) : ℝ) j) ∨
  (j ≤ M1 + 100 - 2 ∧ w = eD' ((pj N1 M1 j + 15 + 3 * (j % 3) : ℕ) : ℝ) j) ∨
  (2 ≤ j ∧ j ≤ M1 + 100 - 2 ∧ w = eX' ((pj N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℝ) j)}

/-- the caps of the column service of the column with the number `t` -/
def columnService (N1 M1 : ℕ) (Y : Finset ℝ) (t : ℕ) : Set Ell := {w |
  (∃ s, s < 3 ∧ w = Dcol N1 Y t (qx N1 M1 (col N1 Y t) + (1 + 4 * s + 2 * (t % 2)))) ∨
  ∃ i : ℕ, col N1 Y t = i ∧ (
    (i ≤ N1 + 100 - 2 ∧ w = eD i ((qx N1 M1 i + 15 + 3 * (i % 3) : ℕ) : ℝ)) ∨
    (2 ≤ i ∧ i ≤ N1 + 100 - 2 ∧ w = eX i ((qx N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℝ)))}

theorem ge_iff_xi (x : ℝ) (i : ℤ) : (i : ℝ) ≤ x ↔ 2 * i ≤ xi x := by
  rw [← not_lt, lt_iff_xi, not_lt]

theorem nbr_le (hg : PT4.Arith.Good N1 Y) {t u m : ℕ} (_ht : t < nn N1 Y) (hu : u < nn N1 Y) (hm : m ≤ N1 + 100) (h : col N1 Y u < m) (htu : t ≤ u + 1) :
    col N1 Y t ≤ m := by
  obtain ⟨s, hs, e⟩ := col_surj hg (x := (m : ℝ)) (Or.inr ⟨m, hm, rfl⟩)
  rw [← e] at h ⊢
  have h1 := (col_lt_iff hg hu hs).1 h
  rcases Nat.lt_or_ge t s with h2 | h2
  · exact (col_mono hg h2 hs).le
  · rw [show t = s by omega]

theorem nbr_ge (hg : PT4.Arith.Good N1 Y) {t u m : ℕ} (ht : t < nn N1 Y) (hu : u < nn N1 Y) (hm : m ≤ N1 + 100) (h : (m : ℝ) < col N1 Y u) (htu : u ≤ t + 1) :
    (m : ℝ) ≤ col N1 Y t := by
  obtain ⟨s, hs, e⟩ := col_surj hg (x := (m : ℝ)) (Or.inr ⟨m, hm, rfl⟩)
  rw [← e] at h ⊢
  have h1 := (col_lt_iff hg hs hu).1 h
  rcases Nat.lt_or_ge s t with h2 | h2
  · exact (col_mono hg h2 ht).le
  · rw [show t = s by omega]

/-- Table 10.1: the columns and the rows of the cells that the caps use. -/
theorem table_10_1 (hg : PT4.Arith.Good N1 Y) (h1 : 1 ≤ N1) {t r : ℕ} (ht : t < nn N1 Y) :
    (∀ j, 1 ≤ j → j ≤ M1 + 100 - 1 → ∀ w ∈ rowService N1 M1 j, w.F (col N1 Y t) r ≤ 0 →
      (pj N1 M1 j = N1 → (N1 : ℝ) ≤ col N1 Y t ∧ col N1 Y t ≤ N1 + 34 ∧ (r ≤ M1 + 58 ∨ M1 + 96 ≤ r)) ∧
      (pj N1 M1 j = N1 + 60 → (N1 : ℝ) + 60 ≤ col N1 Y t ∧ col N1 Y t ≤ N1 + 94 ∧ M1 + 55 ≤ r ∧ r ≤ M1 + 99)) ∧
    (∀ u, 1 ≤ u → u + 2 ≤ nn N1 Y → ∀ w ∈ columnService N1 M1 Y u, w.F (col N1 Y t) r ≤ 0 →
      (qx N1 M1 (col N1 Y u) = M1 → (col N1 Y t ≤ (N1 : ℝ) - 2 ∨ (N1 : ℝ) + 36 ≤ col N1 Y t) ∧ M1 ≤ r ∧ r ≤ M1 + 34) ∧
      (qx N1 M1 (col N1 Y u) = M1 + 60 → (N1 : ℝ) - 5 ≤ col N1 Y t ∧ col N1 Y t ≤ N1 + 39 ∧ M1 + 60 ≤ r ∧ r ≤ M1 + 94)) ∧
    ((cap0 N1 M1 Y .L1).F (col N1 Y t) r ≤ 0 → (N1 : ℝ) + 38 ≤ col N1 Y t ∧ col N1 Y t ≤ N1 + 42 ∧ M1 + 37 ≤ r ∧ r ≤ M1 + 53) ∧
    ((cap0 N1 M1 Y .L2).F (col N1 Y t) r ≤ 0 → (N1 : ℝ) + 44 ≤ col N1 Y t ∧ col N1 Y t ≤ N1 + 52 ∧ M1 + 37 ≤ r ∧ r ≤ M1 + 53) ∧
    ((cap0 N1 M1 Y .L3).F (col N1 Y t) r ≤ 0 → (N1 : ℝ) + 39 ≤ col N1 Y t ∧ col N1 Y t ≤ N1 + 55 ∧ M1 + 54 ≤ r ∧ r ≤ M1 + 58) := by
  have cl := cell hg ht
  have S : ∀ c : Ix0, (∀ u s, c ≠ .cdom u s) → c.Ok N1 M1 Y.card → (cap0 N1 M1 Y c).F (col N1 Y t) r ≤ 0 → Pl N1 M1 Y.card t (xi (col N1 Y t)) r c :=
    fun c _ hc h => non_pl cl ((c0_signs hg hc ht r).2 h)
  have ge : ∀ {i : ℤ}, 2 * i ≤ xi (col N1 Y t) → (i : ℝ) ≤ col N1 Y t := fun h => (ge_iff_xi _ _).2 h
  have le : ∀ {i : ℤ}, xi (col N1 Y t) ≤ 2 * i → col N1 Y t ≤ (i : ℝ) := fun h => (le_iff_xi _ _).2 h
  refine ⟨fun j h2 h3 w hw h => ?_, fun u h2 h3 w hw h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hp : pj N1 M1 j = PR N1 M1 j := rfl
    have hs := PR_spec N1 M1 j
    have Q : 2 * (PR N1 M1 j : ℤ) ≤ xi (col N1 Y t) ∧ xi (col N1 Y t) ≤ 2 * (PR N1 M1 j + 34 : ℕ) ∧ (j : ℤ) - 2 ≤ r ∧ (r : ℤ) ≤ j + 2 := by
      rcases hw with ⟨s, hs, rfl⟩ | ⟨h4, rfl⟩ | ⟨h4, h5, rfl⟩
      · have := S (.rdom j ⟨s, hs⟩) (by simp) ⟨h2, by omega⟩ (by simpa only [cap0, hp, ← Nat.add_assoc] using h)
        simp only [Pl] at this; push_cast; omega
      · have := S (.rD j) (by simp) ⟨h2, by omega⟩ h
        simp only [Pl] at this; push_cast; omega
      · have := S (.rX j) (by simp) ⟨h4, by omega⟩ h
        simp only [Pl] at this; push_cast; omega
    have g1 := ge (i := (PR N1 M1 j : ℤ)) Q.1
    have g2 := le (i := ((PR N1 M1 j + 34 : ℕ) : ℤ)) Q.2.1
    push_cast at g1 g2
    rw [hp]
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> rw [e] at g1 g2 <;> push_cast at g1 g2 <;> refine ⟨g1, by linarith, ?_⟩ <;> omega
  · have hu : u < nn N1 Y := by omega
    have R : qx N1 M1 (col N1 Y u) ≤ r ∧ r ≤ qx N1 M1 (col N1 Y u) + 34 ∧
        ((u ≤ t + 1 ∧ t ≤ u + 1) ∨ ∃ i : ℕ, col N1 Y u = i ∧ (i : ℝ) - 2 ≤ col N1 Y t ∧ col N1 Y t ≤ i + 2) := by
      rcases hw with ⟨s, hs, rfl⟩ | ⟨i, hi, h4⟩
      · have := (signsP (M1 := M1) hg (c := .cdom u ⟨s, hs⟩) ⟨h2, by simp only [nn] at h3; omega⟩ ht r).2 h
        simp only [NonP, nC] at this
        push_cast at this
        exact ⟨by omega, by omega, .inl (by omega)⟩
      · have hi1 : 1 ≤ i := by
          have := col_mono hg (show 0 < u by omega) hu
          rw [col_zero hg, hi] at this
          exact_mod_cast this
        have e := qx_nat (N1 := N1) (M1 := M1) i
        rw [hi, e]
        have k : 2 * ((i : ℤ) - 2) ≤ xi (col N1 Y t) ∧ xi (col N1 Y t) ≤ 2 * ((i : ℤ) + 2) ∧ PC N1 M1 i ≤ r ∧ r ≤ PC N1 M1 i + 34 := by
          rcases h4 with ⟨h5, rfl⟩ | ⟨h5, h6, rfl⟩
          · have := S (.cD i) (by simp) ⟨hi1, by omega⟩ (by simpa only [cap0, e] using h)
            simp only [Pl] at this; omega
          · have := S (.cX i) (by simp) ⟨h5, by omega⟩ (by simpa only [cap0, e] using h)
            simp only [Pl] at this; omega
        have g1 := ge k.1
        have g2 := le k.2.1
        push_cast at g1 g2
        exact ⟨k.2.2.1, k.2.2.2, .inr ⟨i, rfl, g1, g2⟩⟩
    obtain ⟨R1, R2, R3⟩ := R
    refine ⟨fun e => ⟨?_, by omega, by omega⟩, fun e => ⟨?_, ?_, by omega, by omega⟩⟩
    · have k : col N1 Y u < (N1 : ℝ) - 3 ∨ (N1 : ℝ) + 37 < col N1 Y u := by
        by_contra hc
        push Not at hc
        unfold qx at e
        rw [ite_eq_left ⟨hc.1, hc.2⟩] at e
        omega
      have p0 : 0 ≤ col N1 Y u := by rw [← col_zero hg (N1 := N1)]; exact (col_mono hg (show 0 < u by omega) hu).le
      rcases k with k | k
      · left
        have hN : 3 ≤ N1 := by
          have : (3 : ℝ) < N1 := by linarith
          exact_mod_cast this.le
        rcases R3 with R3 | ⟨i, hi, -, g⟩
        · have := nbr_le hg (m := N1 - 3) ht hu (by omega) (by rw [Nat.cast_sub hN]; exact_mod_cast k) R3.2
          rw [Nat.cast_sub hN] at this; push_cast at this; linarith
        · rw [hi] at k
          have : i + 4 ≤ N1 := by
            have : (i : ℝ) + 3 < N1 := by linarith
            exact_mod_cast this
          have : (i : ℝ) + 4 ≤ N1 := by exact_mod_cast this
          linarith
      · right
        rcases R3 with R3 | ⟨i, hi, g, -⟩
        · have := nbr_ge hg (m := N1 + 37) ht hu (by omega) (by push_cast; exact k) R3.1
          push_cast at this; linarith
        · rw [hi] at k
          have : N1 + 38 ≤ i := by exact_mod_cast k
          have : (N1 : ℝ) + 38 ≤ i := by exact_mod_cast this
          linarith
    · have k := (show (N1 : ℝ) - 3 ≤ col N1 Y u ∧ col N1 Y u ≤ N1 + 37 by
        by_contra hc
        unfold qx at e
        rw [ite_eq_right hc] at e
        omega).1
      rcases R3 with R3 | ⟨i, hi, g, -⟩
      · rcases Nat.lt_or_ge N1 4 with h4 | h4
        · have h4' : (N1 : ℝ) < 4 := by exact_mod_cast h4
          have : 0 ≤ col N1 Y t := by
            rw [← col_zero hg (N1 := N1)]
            rcases Nat.eq_zero_or_pos t with h | h
            · rw [h]
            · exact (col_mono hg h ht).le
          linarith
        · have := nbr_ge hg (m := N1 - 4) ht hu (by omega) (by rw [Nat.cast_sub h4]; push_cast; linarith) R3.1
          rw [Nat.cast_sub h4] at this; push_cast at this; linarith
      · rw [hi] at k; linarith
    · have k := (show (N1 : ℝ) - 3 ≤ col N1 Y u ∧ col N1 Y u ≤ N1 + 37 by
        by_contra hc
        unfold qx at e
        rw [ite_eq_right hc] at e
        omega).2
      rcases R3 with R3 | ⟨i, hi, -, g⟩
      · have := nbr_le hg (m := N1 + 38) ht hu (by omega) (by push_cast; linarith) R3.2
        push_cast at this; linarith
      · rw [hi] at k; linarith
  · have := S .L1 (by simp) trivial h
    simp only [Pl] at this
    exact ⟨by exact_mod_cast ge (i := (N1 : ℤ) + 38) (by omega), by exact_mod_cast le (i := (N1 : ℤ) + 42) (by omega), by omega, by omega⟩
  · have := S .L2 (by simp) trivial h
    simp only [Pl] at this
    exact ⟨by exact_mod_cast ge (i := (N1 : ℤ) + 44) (by omega), by exact_mod_cast le (i := (N1 : ℤ) + 52) (by omega), by omega, by omega⟩
  · have := S .L3 (by simp) trivial h
    simp only [Pl] at this
    exact ⟨by exact_mod_cast ge (i := (N1 : ℤ) + 39) (by omega), by exact_mod_cast le (i := (N1 : ℤ) + 55) (by omega), by omega, by omega⟩

/-- `C₀` consists of the row services, the column services and the three level caps. -/
theorem C0_services : C0 N1 M1 Y = {w | (∃ j, 1 ≤ j ∧ j ≤ M1 + 100 - 1 ∧ w ∈ rowService N1 M1 j) ∨
    (∃ t, 1 ≤ t ∧ t + 2 ≤ nn N1 Y ∧ w ∈ columnService N1 M1 Y t) ∨ w = cap0 N1 M1 Y .L1 ∨ w = cap0 N1 M1 Y .L2 ∨ w = cap0 N1 M1 Y .L3} := rfl

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.table_10_1
#print axioms UniquePolytopes.Text.C0_services
