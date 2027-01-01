/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.DegreeGrowth

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The six caps of the example for the field `ℚ(√2)`

SOURCE. "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", Section 11, Example (after Proposition 11.2): for `p = 2√2` the three chord caps for `{j-1, p+1}, {j, p}`, `j = 0, 1, 2`, the chord caps
for `{1-p, p}, {0, 1}` and `{1-p, p+1}, {0, 2}`, and the square cap for `p`, with the columns `p, p+1, 1-p` and integer columns, are an arithmetic system with `ℚ(Y) = ℚ(√2)`, after a translation by an integer and with
disjoint sets of rows.

HAND PROOF. `p^2 = 8` and `2 < p < 3`. Before the translation let the columns be the integers and `p, p+1, 1-p`. All six caps are rigid ((11.1), (11.2)), their holes contain a column, and their regions lie in `x < 19` and in
65 rows on each side of the centre row. So with the centre rows 65, 195, 325, 455, 585, 715 they use disjoint sets of rows, and (A1) to (A3) hold with `N_1 = 29`, `M_1 = 781` after the translation by 2.
(A4): let the integer columns be on the parabola at their places, let the points be in convex position in the order of the columns, and let all caps fit. The three chord caps give a number t such that the points of `p`, `p+1` are
the points of the parabola with the parameters `t`, `t+1` (Lemma 11.1 (b)). The next two chord caps give the parameter `1-t` for the column `1-p`: its point is on two lines with different known directions (Lemma 11.1 (c)). The column
`p^2/2 + 1 = 5` is an integer. So the square cap gives `4 = t^2/2` (Lemma 11.1 (d)), and `t = p` or `t = -p`. The column p is between the columns 0 and 6, so the orientation of the triangle gives `t > 0`, and `t = p`.
The numbers `p+2, p+3, 3-p` are in `ℚ(√2)`, and `√2 = ((p+2) - 2)/2`.

FIDELITY. `System` is Definition 10.1, `chordCap x₁ x₂ x₄ d` is (11.1) for the pairs `{x₁, x₂}`, `{x₃, x₄}` with `x₃ = x₁ + x₂ - x₄` and the centre row d, `squareCap p d` is (11.2). All columns are translated by 2: the chord caps are the chord
caps of the translated columns, and the square cap has its centre moved by 2. The names and the numbers of the caps and of the columns are those of the example; the numbers 29, 781 and the centre rows are our choice, because the paper only says that a
translation and disjoint sets of rows exist. No cited hypothesis. Uses the placement of caps in the module `DegreeGrowth`. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* sqrt_two_system : SAME.
-/

namespace UniquePolytopes.SqrtTwo

open Module PT4.PapSys UniquePolytopes.Strength
open PT4.Fld (pt Ell OK sqc sqc_F sqc_ok chord chord_F chord_ok lemS lemC)

/-- the number `p = 2 √2` -/
noncomputable def p : ℝ := 2 * √2

theorem p_sq : p ^ 2 = 8 := by
  rw [p, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem p_low : 14 / 5 < p := by
  have h : 0 ≤ p := by rw [p]; positivity
  nlinarith [p_sq]

theorem p_up : p < 29 / 10 := by nlinarith [p_sq, p_low]

/-- the six caps before the placement -/
noncomputable def S : List Ell := [chord (-1) (p + 1) 0 p, chord 0 (p + 1) 1 p, chord 1 (p + 1) 2 p, chord (-p + 1) p 0 1, chord (-p + 1) (p + 1) 0 2, sqc p]

/-- the columns that are used, before the translation -/
noncomputable def B : Set ℝ := {-1, 0, 1, 2, 5, ((6 : ℤ) : ℝ), p, p + 1, -p + 1}

theorem B_fin : B.Finite := by simp [B]

theorem chordOK {x y u v : ℝ} (h : x + y = u + v) (hlt : (u - v) ^ 2 < (x - y) ^ 2) (far : (x - y) ^ 2 / 4 < (6 - (x + y) / 2) ^ 2) (hB : {x, y, u, v} ⊆ B) :
    OK (chord x y u v) B := by
  refine chord_ok (n := 6) h hlt ?_ ?_
  · rw [chord_F]; push_cast; linarith
  · rintro s (rfl | rfl | rfl | rfl | rfl)
    · exact hB (by simp)
    · exact hB (by simp)
    · exact hB (by simp)
    · exact hB (by simp)
    · simp [B]

theorem ok : ∀ w ∈ S, OK w B := by
  have h1 := p_low
  have h2 := p_up
  have h3 := p_sq
  intro w hw
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact chordOK (by ring) (by nlinarith) (by nlinarith) (by rintro s (rfl | rfl | rfl | rfl) <;> simp [B])
  · exact chordOK (by ring) (by nlinarith) (by nlinarith) (by rintro s (rfl | rfl | rfl | rfl) <;> simp [B])
  · exact chordOK (by ring) (by nlinarith) (by nlinarith) (by rintro s (rfl | rfl | rfl | rfl) <;> simp [B])
  · exact chordOK (by ring) (by nlinarith) (by nlinarith) (by rintro s (rfl | rfl | rfl | rfl) <;> simp [B])
  · exact chordOK (by ring) (by nlinarith) (by nlinarith) (by rintro s (rfl | rfl | rfl | rfl) <;> simp [B])
  · refine sqc_ok (n := 6) (by linarith) ?_ ?_
    · have k : 4 ≤ 48 / (p * (p ^ 2 - 4)) := by rw [h3, le_div_iff₀ (by linarith)]; linarith
      rw [sqc_F, h3]
      rw [h3] at k
      push_cast
      nlinarith
    · have e : p ^ 2 / 2 + 1 = 5 := by rw [h3]; norm_num
      rw [e]
      rintro s (rfl | rfl | rfl | rfl | rfl) <;> simp [B]

/-- the caps force all columns to their places -/
theorem forced (A : Set ℝ) (a : ℝ → ℝ × ℝ) (H : Hyp S B A a) : ∀ x ∈ B, a x = pt x := by
  have h1 := p_low
  have h2 := p_up
  have h3 := p_sq
  have inA : ∀ x ∈ B, x ∈ A := fun x hx => H.1 hx
  have int : ∀ k : ℤ, (k : ℝ) ∈ B → a k = pt k := fun k hk => H.2.2.1 k (H.1 hk)
  have zm : a (-1) = pt (-1) := by simpa using int (-1) (by simp [B])
  have z0 : a 0 = pt 0 := by simpa using int 0 (by simp [B])
  have z1 : a 1 = pt 1 := by simpa using int 1 (by simp [B])
  have z2 : a 2 = pt 2 := by simpa using int 2 (by simp [B])
  have z5 : a 5 = pt 5 := by simpa using int 5 (by simp [B])
  have z6 : a (6 : ℤ) = pt (6 : ℤ) := int 6 (by simp [B])
  have sub : ∀ {x y u v : ℝ}, x ∈ B → y ∈ B → u ∈ B → v ∈ B → ({x, y, u, v} : Set ℝ) ⊆ A := by
    rintro x y u v h1 h2 h3 h4 s (rfl | rfl | rfl | rfl) <;> exact inA _ (by assumption)
  have q0 := chord_parW (by ring) (sub (by simp [B]) (by simp [B]) (by simp [B]) (by simp [B])) (H.2.2.2 (chord (-1) (p + 1) 0 p) (by simp [S]))
  have q1 := chord_parW (by ring) (sub (by simp [B]) (by simp [B]) (by simp [B]) (by simp [B])) (H.2.2.2 (chord 0 (p + 1) 1 p) (by simp [S]))
  have q2 := chord_parW (by ring) (sub (by simp [B]) (by simp [B]) (by simp [B]) (by simp [B])) (H.2.2.2 (chord 1 (p + 1) 2 p) (by simp [S]))
  have q3 := chord_parW (by ring) (sub (by simp [B]) (by simp [B]) (by simp [B]) (by simp [B])) (H.2.2.2 (chord (-p + 1) p 0 1) (by simp [S]))
  have q4 := chord_parW (by ring) (sub (by simp [B]) (by simp [B]) (by simp [B]) (by simp [B])) (H.2.2.2 (chord (-p + 1) (p + 1) 0 2) (by simp [S]))
  rw [zm, z0] at q0
  rw [z0, z1] at q1
  rw [z1, z2] at q2
  obtain ⟨t, e0, e1⟩ : ∃ t, a p = pt t ∧ a (p + 1) = pt (t + 1) := by
    refine ⟨(a p).1, lemC fun j hj => ?_⟩
    rcases hj with rfl | rfl | rfl
    · rw [zero_sub]; exact q0
    · rw [sub_self]; exact q1
    · rw [show (2 : ℝ) - 1 = 1 by norm_num]; exact q2
  rw [z0, z1, e0] at q3
  rw [z0, z2, e1] at q4
  have e3 : a (-p + 1) = pt (-t + 1) := lemS q3 q4 (by norm_num) (by norm_num) (by linarith) (by ring) (by ring)
  have e5 : p ^ 2 / 2 + 1 = 5 := by rw [h3]; norm_num
  have key : (4 : ℝ) = t ^ 2 / 2 := by
    refine sqc_relW (P := p) (r := 4) (by linarith) ?_ (H.2.2.2 (sqc p) (by simp [S])) zm (by rw [e5, z5]; norm_num) e1 e3 (by norm_num)
    rw [e5]
    exact sub (by simp [B]) (by simp [B]) (by simp [B]) (by simp [B])
  have pos : 0 < t := by
    have o := H.2.1.2 0 (inA _ (by simp [B])) p (inA _ (by simp [B])) _ (inA ((6 : ℤ) : ℝ) (by simp [B])) (by linarith) (by push_cast; linarith)
    rw [z0, z6, e0] at o
    simp only [PT4.PapLay.det3, pt] at o
    push_cast at o
    by_contra hc
    nlinarith
  have same : t = p := (sq_eq_sq₀ pos.le (by linarith)).1 (by linarith)
  subst same
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [zm, z0, z1, z2, z5, z6, e0, e1, e3]

theorem Y_eq : (XX B_fin 2 : Set ℝ) = {p + 2, p + 3, 3 - p} := by
  have h1 := p_low
  have h2 := p_up
  ext x
  rw [Finset.mem_coe, mem_XX]
  constructor
  · rintro ⟨b, hb, hk, rfl⟩
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by norm_num) (hk (-1))
    · exact absurd (by norm_num) (hk 0)
    · exact absurd (by norm_num) (hk 1)
    · exact absurd (by norm_num) (hk 2)
    · exact absurd (by norm_num) (hk 5)
    · exact absurd rfl (hk 6)
    · left; push_cast; ring
    · right; left; push_cast; ring
    · right; right; show _ = _; push_cast; ring
  · have ni : ∀ k : ℤ, p ≠ k := by
      intro k hk
      rw [hk] at h1 h2
      have a1 : (2 : ℤ) < k := by have : (2 : ℝ) < k := by linarith
                                  exact_mod_cast this
      have a2 : k < (3 : ℤ) := by have : (k : ℝ) < 3 := by linarith
                                  exact_mod_cast this
      omega
    rintro (rfl | rfl | rfl)
    · exact ⟨p, by simp [B], ni, by push_cast; ring⟩
    · exact ⟨p + 1, by simp [B], fun k hk => ni (k - 1) (by push_cast; linarith), by push_cast; ring⟩
    · exact ⟨-p + 1, by simp [B], fun k hk => ni (1 - k) (by push_cast; linarith), by push_cast; ring⟩

open PT4.PapLay (chordCap squareCap) in
theorem C_eq : (PP S 65 2 : Set PT4.Arith.Ell) = {chordCap 1 (p + 3) (p + 2) 65, chordCap 2 (p + 3) (p + 2) 195, chordCap 3 (p + 3) (p + 2) 325,
    chordCap (3 - p) (p + 2) 3 455, chordCap (3 - p) (p + 3) 4 585, { squareCap p 715 with c := (squareCap p 715).c + 2 }} := by
  classical
  have c0 : capAt S 65 2 (0 : Fin 6) = chordCap 1 (p + 3) (p + 2) 65 := by
    simp [capAt, S, chord, chordCap]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have c1 : capAt S 65 2 (1 : Fin 6) = chordCap 2 (p + 3) (p + 2) 195 := by
    simp [capAt, S, chord, chordCap]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have c2 : capAt S 65 2 (2 : Fin 6) = chordCap 3 (p + 3) (p + 2) 325 := by
    simp [capAt, S, chord, chordCap]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have c3 : capAt S 65 2 (3 : Fin 6) = chordCap (3 - p) (p + 2) 3 455 := by
    simp [capAt, S, chord, chordCap]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have c4 : capAt S 65 2 (4 : Fin 6) = chordCap (3 - p) (p + 3) 4 585 := by
    simp [capAt, S, chord, chordCap]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have c5 : capAt S 65 2 (5 : Fin 6) = { squareCap p 715 with c := (squareCap p 715).c + 2 } := by
    simp [capAt, S, sqc, squareCap]; refine ⟨?_, ?_, ?_⟩ <;> first | ring1 | (left; ring1)
  rw [← c0, ← c1, ← c2, ← c3, ← c4, ← c5]
  ext w
  simp only [PP, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    have : ∀ j : Fin 6, (capAt S 65 2 j = capAt S 65 2 (0 : Fin 6) ∨ capAt S 65 2 j = capAt S 65 2 (1 : Fin 6) ∨ capAt S 65 2 j = capAt S 65 2 (2 : Fin 6) ∨
        capAt S 65 2 j = capAt S 65 2 (3 : Fin 6) ∨ capAt S 65 2 j = capAt S 65 2 (4 : Fin 6) ∨ capAt S 65 2 j = capAt S 65 2 (5 : Fin 6)) := by
      intro j; fin_cases j <;> simp
    exact this i
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]

theorem C_card : (PP S 65 2).card = 6 := by
  classical
  rw [PP, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  · rfl
  · intro i j h
    have := congrArg PT4.Arith.Ell.d h
    simp only [capAt] at this
    push_cast at this
    have h' : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h')

open PT4.PapLay (chordCap squareCap) in
open IntermediateField in
/-- **The example for `ℚ(√2)`.** The five chord caps and the square cap of the example, translated by 2 and with the centre rows 65, 195, …, 715, are an arithmetic system with the three columns `p + 2, p + 3, 3 - p`, where `p = 2√2`. -/
theorem sqrt_two_system : ∃ (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell),
    PT4.PapLay.System 29 781 Y C₁ ∧
    (Y : Set ℝ) = {2 * √2 + 2, 2 * √2 + 3, 3 - 2 * √2} ∧ Y.card = 3 ∧
    (C₁ : Set PT4.Arith.Ell) = {chordCap 1 (2 * √2 + 3) (2 * √2 + 2) 65, chordCap 2 (2 * √2 + 3) (2 * √2 + 2) 195, chordCap 3 (2 * √2 + 3) (2 * √2 + 2) 325,
      chordCap (3 - 2 * √2) (2 * √2 + 2) 3 455, chordCap (3 - 2 * √2) (2 * √2 + 3) 4 585,
      { squareCap (2 * √2) 715 with c := (squareCap (2 * √2) 715).c + 2 }} ∧ C₁.card = 6 ∧
    IntermediateField.adjoin ℚ (Y : Set ℝ) = ℚ⟮√2⟯ := by
  have h1 := p_low
  have h2 := p_up
  have h3 := p_sq
  have hH : ∀ w ∈ S, w.rho / w.mu + 1 ≤ (65 : ℕ) := by
    intro w hw
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hw
    push_cast
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try
      simp only [chord]
      rw [← le_sub_iff_add_le, div_le_iff₀ (by nlinarith)]
      nlinarith
    simp only [sqc, h3, div_one]
    have k : 48 / (p * (8 - 4)) ≤ 30 / 7 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hR : ∀ w ∈ S, w.rho / w.la + 1 + w.c ≤ (19 : ℕ) := by
    intro w hw
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hw
    push_cast
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try
      simp only [chord, div_one]
      nlinarith
    have p0 : p ≠ 0 := by linarith
    have : (sqc p).rho / (sqc p).la + 1 + (sqc p).c = 12 + 25 * p / 12 := by
      simp only [sqc, h3]; field_simp; ring
    rw [this]; linarith
  have hs := placementE B_fin ok forced 1 le_rfl 65 19 2 7 hH hR
    (by rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> push_cast <;> linarith)
    (by rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> push_cast <;> linarith)
  refine ⟨_, _, hs, Y_eq, ?_, C_eq, C_card, ?_⟩
  · classical
    have : XX B_fin 2 = {p + 2, p + 3, 3 - p} := by
      rw [← Finset.coe_inj, Y_eq]; simp
    rw [this, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; intro h; linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> linarith
  · rw [Y_eq]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      have m : p ∈ ℚ⟮√2⟯ := mul_mem (ofNat_mem _ 2) (IntermediateField.mem_adjoin_simple_self ℚ (√2))
      rintro x (rfl | rfl | rfl)
      · exact add_mem m (ofNat_mem _ 2)
      · exact add_mem m (ofNat_mem _ 3)
      · exact sub_mem (ofNat_mem _ 3) m
    · rw [IntermediateField.adjoin_simple_le_iff]
      have m : p + 2 ∈ IntermediateField.adjoin ℚ ({p + 2, p + 3, 3 - p} : Set ℝ) := IntermediateField.subset_adjoin _ _ (by simp)
      have e : √2 = ((p + 2) - 2) / 2 := by rw [p]; ring
      rw [e]
      exact div_mem (sub_mem m (ofNat_mem _ 2)) (ofNat_mem _ 2)

end UniquePolytopes.SqrtTwo

#print axioms UniquePolytopes.SqrtTwo.sqrt_two_system
