/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LinearSize.PrintedNames
public import Library.LinearSize.Programs
public import Library.LocalSystems.PolytopeOfZero

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The printed construction for a system of equations with one solution

HAND PROOF. Let x be the only solution of a system P with n unknowns.
(1) Small numbers (`Sc`, `th`). S = 1/(8(1 + Σ x_i²)), U_i = S x_i. Then 0 < S ≤ 1/8 and |U_i| ≤ 1/16, and 8(S² + Σ U_i²) = S. Conversely let S' > 0 and U_i' have the relations (11.1). Then the numbers U_i'/S' solve P, so U_i' = S' x_i, and the first relation gives S' = S (`back`).
(2) The names. The names that are not formed from earlier ones are 3 + S and 3 + U_i. The other names are 8(S² + Σ U_i²) - S, (3 + U_a) + (3 + U_b) - (3 + U_c) for a sum, (3 + U_a) - (3 + S) for x_a = 1, and (U_a + U_b)² + S² + U_c² - (S + U_c)² - U_a² - U_b² for a product. Their numbers are 0, 3, 0, 0. By the rules of `PrintedNames.lean` they need at most 4303(B + 1) caps and at most 4303(B + 1) columns (`state`).
(3) Condition (A4). The integer columns have their own values, so the four kinds of names have the values 0, 3, 0, 0. The column 3 + S is between 3 and 4, and the orientation of the three points gives 0 < S' < 1; in the same way U_a' > 0 if x_a > 0 is a condition. So S' = S, U_i' = U_i by (1), and each column has its own number as its value.
(4) The placement (`placement`): N₁ = 2723 and M₁ = 20002 |C₁| + 1 with at most 4303(B + 1) caps in C₁.
(5) The polytope P(C) of the theorem on completion has one vertex for each column, each row and each cap. The set C₀ has at most five caps for each column and for each row and three more (`card_host`). So the number of vertices is at most 6·10⁸ (B + 1). It is not a pyramid, since a facet with all vertices but one would contain three consecutive v_t and three consecutive u_r (`not_pyramid_of_isP`).
(6) The least field is ℚ(Y). All columns are in ℚ(x). The columns 3 + S and, for U_i ≠ 0, 3 + U_i are in Y up to the translation by an integer, so S, U_i and x_i = U_i/S are in ℚ(Y).

FIDELITY. This is the printed proof. The constants are not optimal; the paper has no explicit constants. -/

namespace PT4.OneSol

open PT4.PapSys (LocW Hyp)
open PT4.Fld (pt Ell aff OK sh sh_pt sh_inj far_row far_col)
open PT4.Sz (Prog)

/-! ## 1. The placement -/

theorem shift_det (T : ℝ) (p q r : ℝ × ℝ) :
    PT4.PapLay.det3 (sh T p) (sh T q) (sh T r) = PT4.PapLay.det3 p q r := by
  simp only [PT4.PapLay.det3, sh]
  ring

/-- THE PLACEMENT WITH EXPLICIT NUMBERS. Let all caps of the list S have the region w ≤ 0 in the rows |z| < H and in the columns x < R, and let all columns be between -T and U. Then there is an arithmetic system with N₁ = N₀ + R + T + U and M₁ = 2|S|H + N₀ with at most |S| caps, whose extra columns are the columns b + T for the b in B that are not integers.
Printed words: "We put the caps into disjoint sets of rows, and we get an arithmetic system with N₁ ≤ B₂ and M₁ ≤ B₃(B + 1)."
HAND PROOF. The centres get the rows (2i+1)H, so the bounded regions w ≤ 0 have disjoint vertical projections. All columns are translated by one integer T, the integer columns are filled in, and both margins are appended. Then (A1)-(A3) hold, and (A4) follows from the hypothesis on the list. This is the placement in the short proof of the proposition on arithmetic systems for a number field, with explicit numbers. -/
theorem placement {S : List Ell} {B : Set ℝ} (hf : B.Finite) (ok : ∀ w ∈ S, OK w B) (rig : ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ), Hyp S B A a → ∀ x ∈ B, a x = pt x)
    (N0 : ℕ) (h1N : 1 ≤ N0) {H R T U : ℕ} (hH : ∀ w ∈ S, w.rho / w.mu + 1 ≤ H) (hR : ∀ w ∈ S, w.rho / w.la + 1 + w.c ≤ R) (hB1 : ∀ x ∈ B, 0 < x + T) (hB2 : ∀ x ∈ B, x < U) :
    ∃ (X : Finset ℝ) (C : Finset PT4.Arith.Ell), PT4.PapLay.System (N0 + R + T + U) (2 * S.length * H + N0) X C ∧ C.card ≤ S.length ∧
      ∀ x, x ∈ X ↔ ∃ b ∈ B, (∀ k : ℤ, b ≠ k) ∧ b + T = x := by
  classical
  let n := S.length
  let N1 : ℕ := N0 + R + T + U
  let M1 : ℕ := 2 * n * H + N0
  let X : Finset ℝ := (hf.toFinset.filter (fun b : ℝ => ∀ k : ℤ, b ≠ k)).image (fun b : ℝ => b + T)
  let D : Fin n → ℝ := fun i => (2 * (i : ℝ) + 1) * H
  let C : Fin n → PT4.Arith.Ell := fun i => ⟨(S.get i).la, (S.get i).mu, (S.get i).rho, (S.get i).c + T, D i⟩
  have hN1 : (N1 : ℝ) = N0 + R + T + U := by simp [N1]
  have hM1 : (M1 : ℝ) = 2 * n * H + N0 := by simp [M1]
  have n0 : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
  have n1 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have n2 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have n4 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have okS : ∀ i : Fin n, OK (S.get i) B := fun i => ok _ (List.get_mem S i)
  have hHS : ∀ i : Fin n, (S.get i).rho / (S.get i).mu + 1 ≤ H := fun i => hH _ (List.get_mem S i)
  have hRS : ∀ i : Fin n, (S.get i).rho / (S.get i).la + 1 + (S.get i).c ≤ R := fun i => hR _ (List.get_mem S i)
  have CF : ∀ (i : Fin n) (x z : ℝ), (C i).F x z = (S.get i).F (x - T) (z - D i) := by
    intro i x z
    simp only [C, PT4.Arith.Ell.F, PT4.Fld.Ell.F, (okS i).d]; ring
  have hXm : ∀ x, x ∈ X ↔ ∃ b ∈ B, (∀ k : ℤ, b ≠ k) ∧ b + T = x := by
    intro x
    simp only [X, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, and_assoc]
  have colB : ∀ b ∈ B, b + T ∈ PT4.Arith.Cols (N1 + 100) X := by
    intro b hb
    by_cases h : ∀ k : ℤ, b ≠ k
    · exact .inl ((hXm _).mpr ⟨b, hb, h, rfl⟩)
    · push Not at h
      obtain ⟨k, rfl⟩ := h
      have h1 : (0 : ℤ) < k + T := by exact_mod_cast hB1 _ hb
      have h2 : (k : ℤ) < U := by exact_mod_cast hB2 _ hb
      refine .inr ⟨(k + T).toNat, by simp only [N1]; omega, ?_⟩
      have : (((k + T).toNat : ℤ) : ℝ) = ((k + T : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h1.le]
      push_cast at this; linarith
  have small : ∀ (i : Fin n) (x z : ℝ), (S.get i).F x z ≤ 0 → |z| < H := by
    intro i x z h
    by_contra hc
    push Not at hc
    have : (H : ℝ) ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ n4 hc 2
    linarith [far_row (okS i) (hHS i) (x := x) this]
  have big : ∀ (i : Fin n) (x z : ℝ), (H : ℝ) ≤ |z| → 0 < (S.get i).F x z := by
    intro i x z h
    by_contra hc
    exact absurd (small i x z (not_lt.mp hc)) (not_lt.mpr h)
  have row : ∀ (i : Fin n) (m : ℤ), |(m : ℝ)| < H → ∃ k : ℕ, k < PT4.Arith.mm M1 ∧ (k : ℝ) = D i + m := by
    intro i m hm
    have h1 : |m| < (H : ℤ) := by exact_mod_cast hm
    obtain ⟨h2, h3⟩ := abs_lt.mp h1
    have h4 : (i : ℕ) + 1 ≤ n := i.2
    have h5 : (2 * ((i : ℕ) : ℤ) + 2) * H ≤ 2 * n * H := by
      apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg H); omega
    have h6 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) * H := by positivity
    have h7 : 0 ≤ (2 * ((i : ℕ) : ℤ) + 1) * H + m := by linarith
    refine ⟨((2 * ((i : ℕ) : ℤ) + 1) * H + m).toNat, ?_, ?_⟩
    · have : (((2 * ((i : ℕ) : ℤ) + 1) * H + m).toNat : ℤ) ≤ (M1 : ℤ) := by
        rw [Int.toNat_of_nonneg h7]; simp only [M1]; push_cast; linarith [Int.natCast_nonneg N0]
      have : ((2 * ((i : ℕ) : ℤ) + 1) * H + m).toNat ≤ M1 := by exact_mod_cast this
      simp only [PT4.Arith.mm]; omega
    · have : ((((2 * ((i : ℕ) : ℤ) + 1) * H + m).toNat : ℤ) : ℝ) = (((2 * ((i : ℕ) : ℤ) + 1) * H + m : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h7]
      push_cast at this; simp only [D]; linarith
  have sep : ∀ i j : Fin n, i ≠ j → ∀ z : ℝ, |z - D i| < H → (H : ℝ) ≤ |z - D j| := by
    intro i j hij z hz
    obtain ⟨h1, h2⟩ := abs_lt.mp hz
    rcases lt_or_gt_of_ne hij with h | h
    · have h3 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
      have h4 : D i + 2 * H ≤ D j := by simp only [D]; nlinarith
      rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · have h3 : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
      have h4 : D j + 2 * H ≤ D i := by simp only [D]; nlinarith
      exact le_trans (by linarith) (le_abs_self _)
  have Hpos : ∀ i : Fin n, (0 : ℝ) < H := by
    intro i
    have h1 : 0 < (S.get i).rho / (S.get i).mu := div_pos (okS i).rho (okS i).mu
    linarith [hHS i]
  have hg : PT4.Arith.Good N1 X := by
    intro x hx
    obtain ⟨b, hb, h1, rfl⟩ := (hXm x).mp hx
    refine ⟨hB1 b hb, by linarith [hB2 b hb], fun k hk => h1 (k - T) (by push_cast; linarith)⟩
  have mem : ∀ {w}, w ∈ Finset.univ.image C → ∃ i, C i = w := by
    intro w hw
    obtain ⟨i, -, h⟩ := Finset.mem_image.1 hw
    exact ⟨i, h⟩
  have I1 : ∀ i, ∀ x z : ℝ, (N1 : ℝ) ≤ x ∨ (M1 : ℝ) ≤ z → 0 < (C i).F x z := by
    intro i x z h
    rw [CF]
    rcases h with h | h
    · exact far_col (okS i) (by linarith [hRS i])
    · refine big i _ _ (le_trans ?_ (le_abs_self _))
      have h4 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
      have : D i + H ≤ 2 * n * H := by simp only [D]; nlinarith
      linarith
  refine ⟨X, Finset.univ.image C, ⟨by omega, by omega, hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]), hXm⟩
  · intro w hw
    obtain ⟨i, rfl⟩ := mem hw
    exact ⟨(okS i).la, (okS i).mu, (okS i).rho⟩
  · intro w hw
    obtain ⟨i, rfl⟩ := mem hw
    exact I1 i
  · intro w hw
    obtain ⟨i, rfl⟩ := mem hw
    obtain ⟨x, hx, h⟩ := (okS i).hole
    obtain ⟨t, ht, et⟩ := PT4.Arith.col_surj hg (colB x hx)
    obtain ⟨r, hr, er⟩ := row i 0 (by simpa using Hpos i)
    refine ⟨t, ht, r, hr, ?_⟩
    rw [CF, et, PT4.PapLay.row, er]; simpa using h
  · intro w hw w' hw' ne t _ r _ h
    obtain ⟨i, rfl⟩ := mem hw
    obtain ⟨j, rfl⟩ := mem hw'
    have hij : i ≠ j := fun e => ne (by rw [e])
    rw [CF, CF] at h
    exact absurd h.2 (not_lt.2 (big j _ _ (sep i j hij _ (small i _ _ h.1.le))).le)
  · intro w hw w' hw' t _ r _ h h'
    obtain ⟨i, rfl⟩ := mem hw
    obtain ⟨j, rfl⟩ := mem hw'
    by_cases hij : i = j
    · subst hij; rw [h] at h'; exact lt_irrefl _ h'
    · rw [CF] at h h'
      exact absurd h' (not_lt.2 (big j _ _ (sep i j hij _ (small i _ _ h.le))).le)
  · intro w hw e he
    obtain ⟨i, rfl⟩ := mem hw
    obtain ⟨k, hk⟩ := (okS i).rank ![e 0 + e 1 * T + e 2 * T ^ 2 + e 3 * D i + e 4 * D i ^ 2, e 1 + 2 * T * e 2, e 2, e 3 + 2 * D i * e 4, e 4]
      (fun x hx m hm => by
        obtain ⟨t, ht, et⟩ := PT4.Arith.col_surj hg (colB x hx)
        obtain ⟨r, hr, er⟩ := row i m (small i _ _ hm.le)
        have h1 := he t ht r hr (by rw [CF, et, PT4.PapLay.row, er]; simpa using hm)
        rw [et, PT4.PapLay.row, er] at h1
        simp only [PT4.PapLay.ev] at h1
        simp only [Matrix.cons_val]
        linear_combination h1)
    refine ⟨k, fun x z => ?_⟩
    have := hk (x - T) (z - D i)
    simp only [Matrix.cons_val] at this
    rw [CF, ← this, PT4.PapLay.ev]; ring
  · -- (A4): undo the translation and apply the hypothesis on the list
    intro α conv hint fit x hx
    let A : Set ℝ := {x | x + T ∈ PT4.Arith.Cols (N1 + 100) X}
    have hn3 : 3 ≤ PT4.Arith.nn N1 X := by simp only [PT4.Arith.nn]; omega
    have mono : ∀ a b, a < b → b < PT4.Arith.nn N1 X → PT4.Arith.col N1 X a < PT4.Arith.col N1 X b := fun a b h h' => PT4.Arith.col_mono hg h h'
    have intcol : ∀ k : ℕ, k ≤ N1 + 100 → ∃ t < PT4.Arith.nn N1 X, PT4.Arith.col N1 X t = k := by
      intro k hk
      obtain ⟨t, ht, e⟩ := PT4.Arith.col_surj hg (x := (k : ℝ)) (Or.inr ⟨k, hk, rfl⟩)
      exact ⟨t, ht, e⟩
    obtain ⟨t0, ht0, e0⟩ := intcol 0 (by omega)
    obtain ⟨t1, ht1, e1⟩ := intcol 1 (by omega)
    obtain ⟨t2, ht2, e2⟩ := intcol 2 (by omega)
    have ori : ∀ i j l, i < j → j < l → l < PT4.Arith.nn N1 X →
        0 < PT4.PapLay.det3 (α (PT4.Arith.col N1 X i)) (α (PT4.Arith.col N1 X j)) (α (PT4.Arith.col N1 X l)) := fun i j l h h' h'' =>
      PT4.PapLay.positive mono conv (k := 0) ht0 ht1 ht2 (by simpa using e0) (by simpa using e1) (by simpa using e2)
        (by have := hint 0 (by omega); simpa [PT4.Arith.pt] using this) (by have := hint 1 (by omega); simpa [PT4.Arith.pt] using this)
        (by have := hint 2 (by omega); simpa [PT4.Arith.pt] using this) h h' h''
    have hyp : Hyp S B A (fun x => sh T (α (x + T))) := by
      refine ⟨fun b hb => colB b hb, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨t, ht, e⟩ := PT4.Arith.col_surj hg hx
        obtain ⟨t', ht', e'⟩ := PT4.Arith.col_surj hg hy
        have q := sh_inj T hxy
        rw [← e, ← e'] at q
        have := conv.inj hn3 ht ht' q
        rw [this, e'] at e
        linarith
      · intro x hx y hy y' hy' h h'
        obtain ⟨i, hi, e⟩ := PT4.Arith.col_surj hg hx
        obtain ⟨j, hj, e'⟩ := PT4.Arith.col_surj hg hy
        obtain ⟨l, hl, e''⟩ := PT4.Arith.col_surj hg hy'
        have lt : ∀ {a b}, a < PT4.Arith.nn N1 X → b < PT4.Arith.nn N1 X → PT4.Arith.col N1 X a < PT4.Arith.col N1 X b → a < b :=
          fun ha hb h => (PT4.Arith.col_lt_iff hg ha hb).1 h
        rw [shift_det, ← e, ← e', ← e'']
        exact ori i j l (lt hi hj (by rw [e, e']; linarith)) (lt hj hl (by rw [e', e'']; linarith)) hl
      · intro k hk
        rcases hk with hk | ⟨j, hj, hk⟩
        · obtain ⟨b, _, h1, h2⟩ := (hXm _).mp hk
          exact absurd (by linarith : b = k) (h1 k)
        · show sh T (α (k + T)) = pt k
          rw [hk, hint j hj, show ((j : ℝ), (j : ℝ) ^ 2) = pt (j : ℝ) from rfl, sh_pt, ← hk]; congr 1; ring
      · intro w hw
        obtain ⟨i, rfl⟩ := List.get_of_mem hw
        obtain ⟨f, g, h1, t, ht, r, hr, h2⟩ := fit (C i) (Finset.mem_image_of_mem C (Finset.mem_univ i))
        refine ⟨![f 0 + f 1 * T + f 2 * T ^ 2 + g 0 + g 1 * D i + g 2 * D i ^ 2, f 1 + 2 * T * f 2, f 2], g 1 + 2 * D i * g 2, g 2, ?_, ?_⟩
        · intro x hx m hm
          obtain ⟨t, ht, et⟩ := PT4.Arith.col_surj hg hx
          obtain ⟨r, hr, er⟩ := row i m (small i _ _ hm.le)
          have h3 := h1 t ht r hr (by rw [CF, et, PT4.PapLay.row, er]; simpa using hm)
          rw [et, PT4.PapLay.row, er] at h3
          simp only [aff, PT4.Arith.aff, sh, Matrix.cons_val] at h3 ⊢
          linear_combination h3
        · have eT : PT4.Arith.col N1 X t - T + T = PT4.Arith.col N1 X t := by ring
          refine ⟨PT4.Arith.col N1 X t - T, ?_, (r : ℤ) - (2 * ((i : ℕ) : ℤ) + 1) * H, fun h3 => h2 ?_⟩
          · show PT4.Arith.col N1 X t - T + T ∈ PT4.Arith.Cols (N1 + 100) X
            rw [eT]; exact PT4.Arith.col_mem hg ht
          · simp only [eT] at h3
            simp only [aff, PT4.Arith.aff, sh, Matrix.cons_val, D, PT4.PapLay.row] at h3 ⊢
            push_cast at h3
            linear_combination h3
    obtain ⟨b, hb, _, rfl⟩ := (hXm x).mp hx
    have := rig A _ hyp b hb
    apply sh_inj T
    rw [show ((b + T : ℝ), (b + T : ℝ) ^ 2) = pt (b + T) from rfl, sh_pt, this]; congr 1; ring

/-! ## 2. Small numbers -/

section
variable {n : ℕ} (x : Fin n → ℝ)

/-- S = 1/(8(1 + x_1² + ... + x_n²)) -/
noncomputable def Sc : ℝ := 1 / (8 * (1 + ∑ i, x i ^ 2))

/-- the numbers 3 + S and 3 + U_i with U_i = S x_i -/
noncomputable def th : Option (Fin n) → ℝ
  | none => 3 + Sc x
  | some i => 3 + Sc x * x i

theorem sum_nn : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem Sc_pos : 0 < Sc x := by have := sum_nn x; unfold Sc; positivity

theorem Sc_mul : Sc x * (8 * (1 + ∑ i, x i ^ 2)) = 1 := by
  have := sum_nn x
  exact one_div_mul_cancel (by positivity)

theorem Sc_le : Sc x ≤ 1 / 8 := by nlinarith [Sc_mul x, Sc_pos x, mul_nonneg (Sc_pos x).le (sum_nn x)]

/-- 8(S² + U_1² + ... + U_n²) = S -/
theorem Sc_eq : 8 * (Sc x ^ 2 + ∑ i, (Sc x * x i) ^ 2) = Sc x := by
  have : ∑ i, (Sc x * x i) ^ 2 = Sc x ^ 2 * ∑ i, x i ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; linear_combination Sc x * Sc_mul x

/-- |U_i| ≤ 1/16 -/
theorem U_le (i : Fin n) : |Sc x * x i| ≤ 1 / 16 := by
  have h : x i ^ 2 ≤ ∑ i, x i ^ 2 := Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have p := Sc_pos x
  have m := Sc_mul x
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg p.le (sq_nonneg (x i + 1)), mul_le_mul_of_nonneg_left h p.le]
  · nlinarith [mul_nonneg p.le (sq_nonneg (x i - 1)), mul_le_mul_of_nonneg_left h p.le]

theorem th_bd (i : Option (Fin n)) : 14 / 5 ≤ th x i ∧ th x i ≤ 16 / 5 := by
  cases i with
  | none => have := Sc_pos x; have := Sc_le x; constructor <;> simp only [th] <;> linarith
  | some i => have := abs_le.1 (U_le x i); constructor <;> simp only [th] <;> linarith

theorem th_ab (i : Option (Fin n)) : |th x i| ≤ 40 := by have := th_bd x i; rw [abs_le]; constructor <;> linarith

/-- The relations (11.1) determine S and U_i: if S' > 0 and U_i' have them, then the numbers U_i'/S' solve the system. -/
theorem back (P : Prog) (x : Fin P.n → ℝ) (h1 : ∀ y ∈ P.Sol, y = x) (S' : ℝ) (U : Fin P.n → ℝ) (s0 : 0 < S') (e0 : 8 * (S' ^ 2 + ∑ i, U i ^ 2) = S')
    (ea : ∀ e ∈ P.add, U e.1 + U e.2.1 = U e.2.2) (em : ∀ e ∈ P.mul, U e.1 * U e.2.1 = S' * U e.2.2) (eo : ∀ a ∈ P.one, U a = S') (ep : ∀ a ∈ P.pos, 0 < U a) :
    S' = Sc x ∧ ∀ i, U i = Sc x * x i := by
  have s1 : S' ≠ 0 := s0.ne'
  have h : (fun i => U i / S') ∈ P.Sol := by
    refine ⟨fun e he => ?_, fun e he => ?_, fun a ha => ?_, fun a ha => div_pos (ep a ha) s0⟩
    · show U e.1 / S' + U e.2.1 / S' = U e.2.2 / S'
      rw [← add_div, ea e he]
    · show U e.1 / S' * (U e.2.1 / S') = U e.2.2 / S'
      rw [div_mul_div_comm, em e he, mul_div_mul_left _ _ s1]
    · show U a / S' = 1
      rw [eo a ha, div_self s1]
  have hU : ∀ i, U i = S' * x i := fun i => by rw [← h1 _ h]; field_simp
  have q : S' * (8 * (1 + ∑ i, x i ^ 2)) = 1 := by
    have : ∑ i, U i ^ 2 = S' ^ 2 * ∑ i, x i ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hU]; ring
    rw [this] at e0
    exact mul_left_cancel₀ s1 (by linear_combination e0)
  have e : S' = Sc x := by
    have := Sc_mul x
    have p : (8 * (1 + ∑ i, x i ^ 2)) ≠ 0 := fun z => by rw [z, mul_zero] at this; exact zero_ne_one this
    exact mul_right_cancel₀ p (q.trans this.symm)
  exact ⟨e, fun i => by rw [hU, e]⟩

end

/-! ## 3. The first state and the orientation -/

/-- the state with the columns θ_i, θ_i + 1 and the caps for new columns -/
theorem init {ι : Type} [Fintype ι] {θ : ι → ℝ} {K : Subfield ℝ} (hθ : ∀ i, 14 / 5 ≤ θ i ∧ θ i ≤ 16 / 5) (hK : ∀ i, θ i ∈ K) :
    ∃ S X, St θ K S X ∧ S.length ≤ 3 * Fintype.card ι ∧ X.length ≤ 2 * Fintype.card ι ∧
      ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ), Hyp S (Bs X) A a → ∀ i, ∃ r, a (θ i) = pt r ∧ a (θ i + 1) = pt (r + 1) := by
  classical
  let X : List ℝ := (Finset.univ : Finset ι).toList.flatMap fun i => [θ i, θ i + 1]
  have m0 : ∀ i, θ i ∈ X := fun i => List.mem_flatMap.2 ⟨i, by simp, by simp⟩
  have m1 : ∀ i, θ i + 1 ∈ X := fun i => List.mem_flatMap.2 ⟨i, by simp, by simp⟩
  choose T T3 Tok Tr using fun i => newptb (hθ i).1 ((hθ i).2.trans (by norm_num)) (X := X) (Or.inl (m0 i)) (Or.inl (m1 i))
  let S : List Ell := (Finset.univ : Finset ι).toList.flatMap T
  have sT : ∀ i, T i ⊆ S := fun i w hw => List.mem_flatMap.2 ⟨i, by simp, hw⟩
  refine ⟨S, X, ⟨fun w hw => ?_, fun x hx => ?_, fun i => ⟨m0 i, m1 i⟩⟩, ?_, ?_, fun A a H i => Tr i A a (H.mono (sT i) subset_rfl)⟩
  · obtain ⟨i, -, h⟩ := List.mem_flatMap.1 hw
    exact Tok i w h
  · obtain ⟨i, -, h⟩ := List.mem_flatMap.1 hx
    have b := hθ i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨by rw [abs_le]; constructor <;> linarith, hK i, fun τ => τ i, rfl, fun _ _ _ _ g₀ => (g₀ i).1⟩
    · exact ⟨by rw [abs_le]; constructor <;> linarith, add_mem (hK i) (one_mem K), fun τ => τ i + 1, rfl, fun _ _ _ _ g₀ => (g₀ i).2⟩
  · have h := List.sum_le_card_nsmul ((Finset.univ : Finset ι).toList.map fun i => (T i).length) 3 fun k hk => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hk; exact T3 i
    rw [List.length_map, Finset.length_toList, Finset.card_univ, smul_eq_mul, mul_comm] at h
    rw [List.length_flatMap]; exact h
  · have h := List.sum_le_card_nsmul ((Finset.univ : Finset ι).toList.map fun i => ([θ i, θ i + 1] : List ℝ).length) 2 fun k hk => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hk; exact le_rfl
    rw [List.length_map, Finset.length_toList, Finset.card_univ, smul_eq_mul, mul_comm] at h
    rw [List.length_flatMap]; exact h

/-- the orientation of the columns 3, R, 4 gives 3 < r < 4 for the value r of R -/
theorem between {S : List Ell} {X : List ℝ} {A : Set ℝ} {a : ℝ → ℝ × ℝ} (H : Hyp S (Bs X) A a) {R r : ℝ} (m : R ∈ Bs X) (h : a R = pt r) (h1 : 3 < R) (h2 : R < 4) : 3 < r ∧ r < 4 := by
  have m3 := H.1 (Bs_int X (k := 3) (by norm_num))
  have m4 := H.1 (Bs_int X (k := 4) (by norm_num))
  have e3 := H.2.2.1 3 m3
  have e4 := H.2.2.1 4 m4
  push_cast at m3 m4 e3 e4
  have o := H.2.1.2 3 m3 R (H.1 m) 4 m4 h1 h2
  rw [e3, h, e4] at o
  have det : PT4.PapLay.det3 (pt 3) (pt r) (pt 4) = (r - 3) * (4 - r) := by simp only [PT4.PapLay.det3, pt]; ring
  rw [det] at o
  constructor <;> by_contra q <;> nlinarith

/-! ## 4. The names of a system -/

section
variable {n : ℕ} {x : Fin n → ℝ} {K : Subfield ℝ}

theorem g3 (i : Option (Fin n)) : Gt (th x) K 40 fun τ => 3 + (τ i - 3) := ((Gt.base i (th_ab x i)).le (by omega)).congr fun τ => by ring

theorem g3add (i j : Option (Fin n)) : Gt (th x) K 40 fun τ => 3 + ((τ i - 3) + (τ j - 3)) := by
  have a := th_bd x i; have b := th_bd x j
  have h := ((Gt.base (K := K) i (th_ab x i)).add (Gt.base j (th_ab x j)) (th_ab x i) (th_ab x j) (by rw [abs_le]; constructor <;> linarith)).sub (Gt.int (k := 3) (by norm_num)) (by rw [abs_le]; constructor <;> linarith) (by norm_num) (by push_cast; rw [abs_le]; constructor <;> linarith)
  exact (h.congr fun τ => by push_cast; ring).le (by omega)

theorem sm (i : Option (Fin n)) : |th x i - 3| ≤ 1 / 8 := by
  cases i with
  | none => have := Sc_pos x; have := Sc_le x; simp only [th]; rw [abs_le]; constructor <;> linarith
  | some i => have := abs_le.1 (U_le x i); simp only [th]; rw [abs_le]; constructor <;> linarith

/-- |F| ≤ 3/16 for F = U_a + U_b and F = S + U_c -/
theorem sm2 (i : Option (Fin n)) (j : Fin n) : |(th x i - 3) + (th x (some j) - 3)| ≤ 1 / 5 := by
  have a := abs_le.1 (sm (x := x) i); have b := abs_le.1 (U_le x j)
  simp only [th] at a b ⊢
  rw [abs_le]; constructor <;> linarith

/-- F² for F = S, U_i -/
theorem sq1 (i : Option (Fin n)) : Gt (th x) K 520 fun τ => (τ i - 3) ^ 2 := (g3 i).sq ((sm i).trans (by norm_num))

/-- F² for F = U_a + U_b, S + U_c -/
theorem sq2 (i : Option (Fin n)) (j : Fin n) : Gt (th x) K 520 fun τ => ((τ i - 3) + (τ (some j) - 3)) ^ 2 := (g3add i (some j)).sq (sm2 i j)

theorem sq_s (i : Option (Fin n)) : 0 ≤ (th x i - 3) ^ 2 ∧ (th x i - 3) ^ 2 ≤ 1 / 64 := ⟨sq_nonneg _, by have := abs_le.1 (sm (x := x) i); nlinarith⟩

theorem part_le (s : Finset (Fin n)) : 0 ≤ (th x none - 3) ^ 2 + ∑ i ∈ s, (th x (some i) - 3) ^ 2 ∧ (th x none - 3) ^ 2 + ∑ i ∈ s, (th x (some i) - 3) ^ 2 ≤ 1 / 64 := by
  have h : ∑ i ∈ s, (th x (some i) - 3) ^ 2 ≤ ∑ i, (th x (some i) - 3) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ => sq_nonneg _
  have h0 : 0 ≤ ∑ i ∈ s, (th x (some i) - 3) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e := Sc_eq x
  have := Sc_le x
  simp only [th, add_sub_cancel_left] at h h0 ⊢
  exact ⟨by positivity, by linarith⟩

/-- the partial sums of S² + U_1² + ... + U_n² -/
theorem parts (s : Finset (Fin n)) : Gt (th x) K (520 + 530 * s.card) fun τ => (τ none - 3) ^ 2 + ∑ i ∈ s, (τ (some i) - 3) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (sq1 none).congr fun τ => by simp
  | insert i s hi ih =>
    have a := part_le (x := x) s; have b := sq_s (x := x) (some i)
    have h := ih.add (sq1 (some i)) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
    rw [Finset.card_insert_of_notMem hi]
    exact (h.congr fun τ => by rw [Finset.sum_insert hi]; ring).le (by omega)

/-- the name 8(S² + U_1² + ... + U_n²) - S -/
theorem first : Gt (th x) K (4300 * (n + 1)) fun τ => 8 * ((τ none - 3) ^ 2 + ∑ i, (τ (some i) - 3) ^ 2) - (τ none - 3) := by
  have a := part_le (x := x) Finset.univ
  have b := abs_le.1 (sm (x := x) none)
  have h := parts (x := x) (K := K) Finset.univ
  have t := th_bd x none
  have h2 := h.add h (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  have h4 := h2.add h2 (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  have h8 := h4.add h4 (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  have s := (Gt.base (K := K) none (th_ab x none)).sub (Gt.int (k := 3) (by norm_num)) (th_ab x none) (by norm_num) (by push_cast; rw [abs_le]; constructor <;> linarith)
  have r := h8.sub s (by rw [abs_le]; constructor <;> linarith) (by push_cast; rw [abs_le]; constructor <;> linarith) (by push_cast; rw [abs_le]; constructor <;> linarith)
  refine (r.congr fun τ => by push_cast; ring).le ?_
  rw [Finset.card_univ, Fintype.card_fin]; omega

/-- the name for a product -/
def fmul (a b c : Fin n) (τ : Option (Fin n) → ℝ) : ℝ :=
  ((τ (some a) - 3) + (τ (some b) - 3)) ^ 2 + (τ none - 3) ^ 2 + (τ (some c) - 3) ^ 2 - ((τ none - 3) + (τ (some c) - 3)) ^ 2 - (τ (some a) - 3) ^ 2 - (τ (some b) - 3) ^ 2

theorem gmul (a b c : Fin n) : Gt (th x) K 3170 (fmul a b c) := by
  have q1 := sq_s (x := x) none; have q2 := sq_s (x := x) (some a); have q3 := sq_s (x := x) (some b); have q4 := sq_s (x := x) (some c)
  have r1 : 0 ≤ ((th x (some a) - 3) + (th x (some b) - 3)) ^ 2 ∧ ((th x (some a) - 3) + (th x (some b) - 3)) ^ 2 ≤ 1 := ⟨sq_nonneg _, by have := abs_le.1 (sm2 (x := x) (some a) b); nlinarith⟩
  have r2 : 0 ≤ ((th x none - 3) + (th x (some c) - 3)) ^ 2 ∧ ((th x none - 3) + (th x (some c) - 3)) ^ 2 ≤ 1 := ⟨sq_nonneg _, by have := abs_le.1 (sm2 (x := x) none c); nlinarith⟩
  have h1 := (sq2 (x := x) (K := K) (some a) b).add (sq1 none) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  have h2 := h1.add (sq1 (some c)) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  have h3 := h2.sub (sq2 none c) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  have h4 := h3.sub (sq1 (some a)) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  have h5 := h4.sub (sq1 (some b)) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  exact h5

/-- the name for a sum -/
def fadd (a b c : Fin n) (τ : Option (Fin n) → ℝ) : ℝ := τ (some a) + τ (some b) - τ (some c)

theorem gadd (a b c : Fin n) : Gt (th x) K 3170 (fadd a b c) := by
  have q2 := th_bd x (some a); have q3 := th_bd x (some b); have q4 := th_bd x (some c)
  have h1 := (Gt.base (K := K) (some a) (th_ab x _)).add (Gt.base (some b) (th_ab x _)) (th_ab x _) (th_ab x _) (by rw [abs_le]; constructor <;> linarith)
  have h2 := h1.sub (Gt.base (some c) (th_ab x _)) (by rw [abs_le]; constructor <;> linarith) (th_ab x _) (by rw [abs_le]; constructor <;> linarith)
  exact Gt.le h2 (by omega)

/-- the name for x_a = 1 -/
def fone (a : Fin n) (τ : Option (Fin n) → ℝ) : ℝ := τ (some a) - τ none

theorem gone (a : Fin n) : Gt (th x) K 3170 (fone a) := by
  have q2 := th_bd x (some a); have q3 := th_bd x none
  have h1 := (Gt.base (K := K) (some a) (th_ab x _)).sub (Gt.base none (th_ab x _)) (th_ab x _) (th_ab x _) (by rw [abs_le]; constructor <;> linarith)
  exact Gt.le h1 (by omega)

end

/-! ## 5. All columns are forced -/

/-- THE NAMES OF THE SYSTEM. For the only solution x of a system P with B unknowns and conditions there are at most 4303(B + 1) caps and at most 4303(B + 1) columns that are not integers, such that under the hypotheses of (A4) each column has its own number as its value.
Printed words: "In particular the four kinds of names above have the values 0,3,0,0. So S' and U_i' satisfy the equations in (11.1). ... By the first step S'=S and U_i'=U_i. Hence each column has its own number as its value."
HAND PROOF. See (2) and (3) of the heading. -/
theorem state (P : Prog) (x : Fin P.n → ℝ) (hx : x ∈ P.Sol) (h1 : ∀ y ∈ P.Sol, y = x) {K : Subfield ℝ} (hK : ∀ i, x i ∈ K) :
    ∃ S X, St (th x) K S X ∧ S.length ≤ 4303 * (P.size + 1) ∧ X.length ≤ 4303 * (P.size + 1) ∧ ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ), Hyp S (Bs X) A a → ∀ y ∈ Bs X, a y = pt y := by
  have sK : Sc x ∈ K := div_mem (one_mem K) (mul_mem (ofNat_mem K 8) (add_mem (one_mem K) (sum_mem fun i _ => pow_mem (hK i) 2)))
  have tK : ∀ i, th x i ∈ K := fun i => by
    cases i with
    | none => exact add_mem (ofNat_mem K 3) sK
    | some i => exact add_mem (ofNat_mem K 3) (mul_mem sK (hK i))
  obtain ⟨S0, X0, s0, l0, l0', new⟩ := init (θ := th x) (K := K) (th_bd x) tK
  obtain ⟨S1, X1, e1, k1⟩ := first (x := x) (K := K) S0 X0 s0
  let L : List ((Option (Fin P.n) → ℝ) → ℝ) := (P.add.map fun e => fadd e.1 e.2.1 e.2.2) ++ (P.mul.map fun e => fmul e.1 e.2.1 e.2.2) ++ P.one.map fone
  obtain ⟨S2, X2, e2, k2⟩ := gets (c := 3170) L (fun f hf => by
    simp only [L, List.mem_append, List.mem_map] at hf
    rcases hf with (⟨e, -, rfl⟩ | ⟨e, -, rfl⟩) | ⟨e, -, rfl⟩
    exacts [gadd _ _ _, gmul _ _ _, gone _]) e1.st
  have Ll : L.length = P.add.length + P.mul.length + P.one.length := by simp [L, add_assoc]
  have cd : Fintype.card (Option (Fin P.n)) = P.n + 1 := by simp
  have sz : P.size = P.n + P.add.length + P.mul.length + P.one.length + P.pos.length := rfl
  refine ⟨S2, X2, e2.st, ?_, ?_, fun A a H => ?_⟩
  · have := e1.lS; have := e2.lS; rw [Ll] at this; omega
  · have := e1.lX; have := e2.lX; rw [Ll] at this; omega
  have H1 : Hyp S1 (Bs X1) A a := H.mono e2.sS (Bs_mono e2.sX)
  have H0 : Hyp S0 (Bs X0) A a := H1.mono e1.sS (Bs_mono e1.sX)
  choose τ g₀ using new A a H0
  have g₀ : ∀ i, a (th x i) = pt (τ i) ∧ a (th x i + 1) = pt (τ i + 1) := g₀
  -- a name whose number is an integer has this integer as its value
  have val : ∀ {f : (Option (Fin P.n) → ℝ) → ℝ} {S X}, Hyp S (Bs X) A a → Kw (th x) S X f → ∀ k : ℤ, f (th x) = k → f τ = k := fun {f S X} H' h k e => by
    have a1 := h.2 A a τ H' g₀
    have a2 := h.1
    rw [e] at a1 a2
    rw [H'.2.2.1 k (H'.1 a2)] at a1
    exact (congrArg Prod.fst a1).symm
  have v0 := val H1 k1.zero 0 (by simp only [th, add_sub_cancel_left]; push_cast; linarith [Sc_eq x])
  have va : ∀ e ∈ P.add, fadd e.1 e.2.1 e.2.2 τ = 3 := fun e he => by
    have := val H (k2 _ (by simp only [L, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨e, he, rfl⟩))) 3 (by simp only [fadd, th]; push_cast; linear_combination Sc x * hx.1 e he)
    exact_mod_cast this
  have vm : ∀ e ∈ P.mul, fmul e.1 e.2.1 e.2.2 τ = 0 := fun e he => by
    have := val H (k2 _ (by simp only [L, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨e, he, rfl⟩))) 0 (by simp only [fmul, th]; push_cast; linear_combination 2 * Sc x ^ 2 * hx.2.1 e he)
    exact_mod_cast this
  have vo : ∀ b ∈ P.one, fone b τ = 0 := fun b hb => by
    have := val H (k2 _ (by simp only [L, List.mem_append, List.mem_map]; exact Or.inr ⟨b, hb, rfl⟩)) 0 (by simp only [fone, th]; push_cast; linear_combination Sc x * hx.2.2.1 b hb)
    exact_mod_cast this
  have pS := between H0 (Or.inl (s0.base none).1) (g₀ none).1 (by simp only [th]; linarith [Sc_pos x]) (by linarith [(th_bd x none).2])
  have pU : ∀ b ∈ P.pos, 0 < τ (some b) - 3 := fun b hb => by
    have := between H0 (Or.inl (s0.base (some b)).1) (g₀ (some b)).1 (by simp only [th]; linarith [mul_pos (Sc_pos x) (hx.2.2.2 b hb)]) (by linarith [(th_bd x (some b)).2])
    linarith [this.1]
  obtain ⟨r1, r2⟩ := back P x h1 (τ none - 3) (fun i => τ (some i) - 3) (by linarith [pS.1]) (by push_cast at v0; linarith) (fun e he => by have := va e he; simp only [fadd] at this; linarith)
    (fun e he => by have := vm e he; simp only [fmul] at this; linear_combination this / 2) (fun b hb => by have := vo b hb; simp only [fone] at this; linarith) pU
  have eτ : τ = th x := funext fun i => by
    cases i with
    | none => simp only [th]; linarith
    | some i => have := r2 i; simp only [th]; linarith
  rintro y (hy | ⟨k, hk, rfl⟩)
  · obtain ⟨-, -, f, rfl, ev⟩ := e2.st.col y hy
    rw [ev A a τ H g₀, eτ]
  · exact H.2.2.1 k (H.1 (Bs_int X2 hk))

/-! ## 6. The number of caps in C₀ -/

section
open PT4.PapLay (System Name IsP)
open PT4.Arith (nn mm col)

/-- The set C₀ has at most five caps for each column and for each row and three more. HAND PROOF. For the row j there are the three caps D(p + 1 + 4s + 2(j mod 2), j), s = 0, 1, 2, one cap D' and one cap X'. For the column x there are the three caps D'_x and, if x is an integer, one cap D and one cap X. -/
theorem card_host {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ C : Finset PT4.Arith.Ell} (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) : C.card ≤ 5 * mm M1 + 5 * nn N1 Y + 3 + C₁.card := by
  classical
  open PT4.Arith PT4.PapForm in
  let g : (Fin (mm M1) × Fin 5) ⊕ (Fin (nn N1 Y) × Fin 5) ⊕ Fin 3 → PT4.Arith.Ell
    | .inl (j, s) => if (s : ℕ) < 3 then eD ((pj N1 M1 j + (1 + 4 * s + 2 * (j % 2)) : ℕ) : ℝ) (j : ℕ) else if (s : ℕ) = 3 then eD' ((pj N1 M1 j + 15 + 3 * (j % 3) : ℕ) : ℝ) (j : ℕ) else eX' ((pj N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℝ) (j : ℕ)
    | .inr (.inl (t, s)) => if (s : ℕ) < 3 then Dcol N1 Y t (qx N1 M1 (col N1 Y t) + (1 + 4 * s + 2 * (t % 2))) else
        if (s : ℕ) = 3 then eD (⌊col N1 Y t⌋₊ : ℕ) ((qx N1 M1 (⌊col N1 Y t⌋₊ : ℕ) + 15 + 3 * (⌊col N1 Y t⌋₊ % 3) : ℕ) : ℝ) else eX (⌊col N1 Y t⌋₊ : ℕ) ((qx N1 M1 (⌊col N1 Y t⌋₊ : ℕ) + 24 + 3 * (⌊col N1 Y t⌋₊ % 4) : ℕ) : ℝ)
    | .inr (.inr k) => ![⟨15, 1, 64, N1 + 40, M1 + 45⟩, ⟨15, 4, 256, N1 + 48, M1 + 45⟩, ⟨1, 15, 64, N1 + 47, M1 + 56⟩] k
  have sub : C ⊆ Finset.univ.image g ∪ C₁ := fun w hw => by
    rw [Finset.mem_union, Finset.mem_image]
    rcases (hC w).1 hw with h | h
    swap
    · exact Or.inr h
    refine Or.inl ?_
    rcases h with ⟨j, j1, j2, h⟩ | ⟨t, t1, t2, h⟩ | rfl | rfl | rfl
    · have jm : j < mm M1 := by simp only [PT4.Arith.mm]; omega
      rcases h with ⟨s, hs, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, rfl⟩
      · exact ⟨.inl (⟨j, jm⟩, ⟨s, by omega⟩), Finset.mem_univ _, by simp [g, hs]⟩
      · exact ⟨.inl (⟨j, jm⟩, 3), Finset.mem_univ _, by simp [g]⟩
      · exact ⟨.inl (⟨j, jm⟩, 4), Finset.mem_univ _, by simp [g]⟩
    · have tm : t < nn N1 Y := by omega
      rcases h with ⟨s, hs, rfl⟩ | ⟨i, e, ⟨-, rfl⟩ | ⟨-, -, rfl⟩⟩
      · exact ⟨.inr (.inl (⟨t, tm⟩, ⟨s, by omega⟩)), Finset.mem_univ _, by simp [g, hs]⟩
      · exact ⟨.inr (.inl (⟨t, tm⟩, 3)), Finset.mem_univ _, by simp [g, e]⟩
      · exact ⟨.inr (.inl (⟨t, tm⟩, 4)), Finset.mem_univ _, by simp [g, e]⟩
    · exact ⟨.inr (.inr 0), Finset.mem_univ _, by simp [g]⟩
    · exact ⟨.inr (.inr 1), Finset.mem_univ _, by simp [g]⟩
    · exact ⟨.inr (.inr 2), Finset.mem_univ _, by simp [g]⟩
  have a := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have b : (Finset.univ.image g).card ≤ _ := Finset.card_image_le
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at b
  omega

/-! ## 7. The polytope -/

/-- **THE PRINTED CONSTRUCTION FOR A SYSTEM WITH ONE SOLUTION.** There is a constant c (here 6·10⁸) such that for each system P of B unknowns and conditions with exactly one real solution x there is an arithmetic system (N₁, M₁, Y, C₁) with N₁ ≤ 2723 and M₁ ≤ 10⁸(B + 1), for which the polytope P(C) of the theorem on completion, C = C₀ ∪ C₁ with the printed set C₀, has at most c(B + 1) vertices, is projectively unique, is not a pyramid and has the least field of realization ℚ(x).
HAND PROOF. (4), (5) and (6) of the heading.
FIDELITY. The polytope is the printed one: `System` is the definition of an arithmetic system, `PT4.PapForm.C0` is the printed set C₀, and `IsP` is the definition of P(C). The caps in C₁ are the chord caps and the square caps of the printed list of names. -/
theorem printed_length (P : Prog) (x : Fin P.n → ℝ) (hx : x ∈ P.Sol) (h1 : ∀ y ∈ P.Sol, y = x) :
    ∃ (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ C : Finset PT4.Arith.Ell) (p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ), N1 ≤ 2723 ∧ M1 ≤ 10 ^ 8 * (P.size + 1) ∧ System N1 M1 Y C₁ ∧
      (∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) ∧ IsP (nn N1 Y) (mm M1) (col N1 Y) PT4.PapLay.row C p ∧ Fintype.card (Name (nn N1 Y) (mm M1) C) ≤ 6 * 10 ^ 8 * (P.size + 1) ∧
      PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p ∧ ¬ PT4FlagP.IsPyramid p ∧
      ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), PU6.IsPolytope w ∧ PU6.CombEquiv p w ∧ ∀ i j, w i j ∈ L) ↔ Subfield.closure (Set.range x) ≤ L := by
  classical
  obtain ⟨S, X, st, lS, lX, rig⟩ := state P x hx h1 (K := Subfield.closure (Set.range x)) fun i => Subfield.subset_closure ⟨i, rfl⟩
  have fin : (Bs X).Finite := by
    refine ((List.finite_toSet X).union ((Set.finite_Icc (-60 : ℤ) 60).image fun k : ℤ => (k : ℝ))).subset ?_
    rintro y (h | ⟨k, h, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, abs_le.1 h, rfl⟩
  have bd : ∀ y ∈ Bs X, |y| ≤ 60 := by
    rintro y (h | ⟨k, h, rfl⟩)
    · exact (st.col y h).1.trans (by norm_num)
    · exact_mod_cast h
  obtain ⟨Y, C₁, sys, cC, mY⟩ := placement fin (fun w hw => (st.ok w hw).ok) rig 1 le_rfl (H := 10001) (R := 2600) (T := 61) (U := 61) (fun w hw => (st.ok w hw).row) (fun w hw => (st.ok w hw).col)
    (fun y hy => by have := abs_le.1 (bd y hy); push_cast; linarith) (fun y hy => by have := abs_le.1 (bd y hy); push_cast; linarith)
  have cY : Y.card ≤ X.length := by
    refine (Finset.card_le_card (t := X.toFinset.image fun b => b + ((61 : ℕ) : ℝ)) fun y hy => ?_).trans (Finset.card_image_le.trans (List.toFinset_card_le X))
    obtain ⟨b, hb, h, rfl⟩ := (mY y).1 hy
    rcases hb with hb | ⟨k, -, rfl⟩
    · exact Finset.mem_image.2 ⟨b, List.mem_toFinset.2 hb, rfl⟩
    · exact absurd rfl (h k)
  obtain ⟨C, hC⟩ := PT4.LocSys.exists_union sys
  have comp := (PT4.LocSys.completion_printed_set sys hC).2
  obtain ⟨p, hp⟩ := comp.2.2.2.2.1
  obtain ⟨pu, fld⟩ := comp.2.2.2.2.2 p hp
  refine ⟨_, _, Y, C₁, C, p, by norm_num, by omega, sys, hC, hp, ?_, hp.1, pu, PT4.LocSys.not_pyramid_of_isP sys.hY hp, fun L => (fld L).trans ⟨fun h => ?_, fun h y hy => ?_⟩⟩
  · have := card_host hC
    have e : Fintype.card (Name (nn (1 + 2600 + 61 + 61) Y) (mm (2 * S.length * 10001 + 1)) C) = nn (1 + 2600 + 61 + 61) Y + (mm (2 * S.length * 10001 + 1) + C.card) := by simp [Name]
    rw [e]
    have e1 : nn (1 + 2600 + 61 + 61) Y = 1 + 2600 + 61 + 61 + Y.card + 100 + 1 := rfl
    have e2 : mm (2 * S.length * 10001 + 1) = 2 * S.length * 10001 + 1 + 100 + 1 := rfl
    omega
  · -- S and U_i are in L
    have sL : ∀ i, th x i ≠ 3 → th x i - 3 ∈ L := fun i h3 => by
      have m : th x i + ((61 : ℕ) : ℝ) ∈ Y := (mY _).2 ⟨_, Or.inl (st.base i).1, fun k hk => h3 ?_, rfl⟩
      · have := sub_mem (h _ m) (natCast_mem L 64)
        have e : th x i + ((61 : ℕ) : ℝ) - ((64 : ℕ) : ℝ) = th x i - 3 := by push_cast; ring
        rwa [e] at this
      · have b := th_bd x i
        rw [hk] at b ⊢
        have b1 : (2 : ℤ) < k := by have : (2 : ℝ) < k := by linarith
                                    exact_mod_cast this
        have b2 : k < 4 := by have : (k : ℝ) < 4 := by linarith
                              exact_mod_cast this
        have : k = 3 := by omega
        rw [this]; norm_num
    have p := Sc_pos x
    have s0 : Sc x ∈ L := by have := sL none (by simp only [th]; linarith); simpa [th] using this
    rw [Subfield.closure_le]
    rintro _ ⟨i, rfl⟩
    by_cases z : x i = 0
    · rw [z]; exact zero_mem L
    · have u : Sc x * x i ∈ L := by have := sL (some i) (by simp only [th]; simpa using ⟨p.ne', z⟩); simpa [th] using this
      have e : x i = Sc x * x i / Sc x := by field_simp
      rw [e]; exact div_mem u s0
  · obtain ⟨b, hb, -, rfl⟩ := (mY y).1 hy
    exact add_mem (h (mem_K st hb)) (natCast_mem L 61)

end

end PT4.OneSol
