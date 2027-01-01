/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.ManyTypesPerField
public import UniquePolytopes.Remarks.CapPool

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Arithmetic systems with many caps in a square array

HAND PROOF. Take one arithmetic system for the field `K`. Its caps are positive outside the columns `x < n_1` and the rows `z < m_1`. Enlarge the grid, and keep the old caps. In the new part of the grid put `M` disjoint squares of side `4r`, with
centres at distance `5r`, and put into each square a translate of a cap of the pool (module `CapPool`). The result is an arithmetic system again (`extend`): the new caps are rigid, their holes contain the centre cells, and their regions are disjoint from
each other and from the old caps; condition (A4) holds, because the old caps give it. So Theorem 10.2 gives a projectively unique polytope with the least field `K`. Its number of vertices is `B + M`, where `B` depends only on the grid.
Let `f`, `g` be two choices of the caps, and let an isomorphism of the two polytopes fix four consecutive `v_t` and four consecutive `u_r`. As in the proof of `field_count` (module `ManyTypesPerField`) it is induced by a scalar. So each cap of `f` is a positive multiple of a cap of
`g`. The cap in square number `k` is negative at the centre of this square, so the other cap is also the one in square `k`. Both have the value `-1` at the centre, so they are equal, and `f = g`. So one type has at most `(B + M)^8` choices.

FIDELITY. These lemmas have the parts of the proof of Proposition 11.6 on the polytopes and on the equivalent choices. They are steps of the theorem `field_count_four` (module `FieldCountFour`), and `CLAIMS.tsv` has no row for them.
-/

namespace UniquePolytopes.Strength.Dense

open PT4.PapLay PT4.Arith PT4.PapSys

variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ C₁' : Finset Ell}

open Classical in
theorem extend {n1 m1 : ℕ} (hs : System N1 M1 Y C₁) (small : ∀ w ∈ C₁, ∀ x z : ℝ, (n1 : ℝ) ≤ x ∨ (m1 : ℝ) ≤ z → 0 < w.F x z) (E : Finset Ell) (cap : ∀ w ∈ E, IsCap w)
    (box : ∀ w ∈ E, ∀ x z : ℝ, w.F x z ≤ 0 → ((n1 : ℝ) ≤ x ∧ x < N1) ∧ (m1 : ℝ) ≤ z ∧ z < M1) (hole : ∀ w ∈ E, ∃ p q : ℕ, w.F p q < 0)
    (disj : ∀ w ∈ E, ∀ w' ∈ E, w ≠ w' → ∀ x z : ℝ, w.F x z ≤ 0 → 0 < w'.F x z)
    (rig : ∀ w ∈ E, ∀ e : Fin 5 → ℝ, (∀ p q : ℤ, w.F p q = 0 → ev e p q = 0) → ∃ k : ℝ, ∀ y s, ev e y s = k * w.F y s) : System N1 M1 Y (C₁ ∪ E) := by
  have cell : ∀ {p q : ℕ}, (p : ℝ) < N1 → (q : ℝ) < M1 → ∃ t < nn N1 Y, col N1 Y t = p ∧ q < mm M1 := by
    intro p q h h'
    have h : p < N1 := by exact_mod_cast h
    have h' : q < M1 := by exact_mod_cast h'
    obtain ⟨t, ht, e⟩ := col_surj hs.hY (x := (p : ℝ)) (Or.inr ⟨p, by omega, rfl⟩)
    exact ⟨t, ht, e, by simp only [mm]; omega⟩
  have sep : ∀ w ∈ C₁ ∪ E, ∀ w' ∈ C₁ ∪ E, w ≠ w' → (w ∈ E ∨ w' ∈ E) → ∀ x z : ℝ, w.F x z ≤ 0 → 0 < w'.F x z := by
    intro w hw w' hw' ne h x z hz
    by_cases h1 : w ∈ E
    · by_cases h2 : w' ∈ E
      · exact disj w h1 w' h2 ne x z hz
      · exact small w' ((Finset.mem_union.1 hw').resolve_right h2) x z (Or.inl (box w h1 x z hz).1.1)
    · have h2 := h.resolve_left h1
      by_contra hc
      exact absurd (small w ((Finset.mem_union.1 hw).resolve_right h1) x z (Or.inl (box w' h2 x z (not_lt.1 hc)).1.1)) (not_lt.2 hz)
  refine ⟨hs.hN, hs.hM, hs.hY, fun w hw => ?_, fun w hw x z h => ?_, fun w hw => ?_, fun w hw w' hw' ne t ht r hr h => ?_, fun w hw w' hw' t ht r hr h h' => ?_, fun w hw => ?_, fun α c i f => hs.A4 α c i fun w hw => f w (Finset.mem_union_left _ hw)⟩
  · rcases Finset.mem_union.1 hw with h | h
    exacts [hs.caps w h, cap w h]
  · rcases Finset.mem_union.1 hw with h' | h'
    · exact hs.A1 w h' x z h
    · by_contra hc
      obtain ⟨⟨-, a⟩, -, b⟩ := box w h' x z (not_lt.1 hc)
      rcases h with h | h <;> linarith
  · rcases Finset.mem_union.1 hw with h | h
    · exact hs.A2hole w h
    · obtain ⟨p, q, hpq⟩ := hole w h
      obtain ⟨⟨-, a⟩, -, b⟩ := box w h _ _ hpq.le
      obtain ⟨t, ht, e, hq⟩ := cell a b
      exact ⟨t, ht, q, hq, by rw [e]; exact hpq⟩
  · by_cases k : w ∈ E ∨ w' ∈ E
    · exact absurd (sep w hw w' hw' ne k _ _ h.1.le) (not_lt.2 h.2.le)
    · push Not at k
      exact hs.A2disj w ((Finset.mem_union.1 hw).resolve_right k.1) w' ((Finset.mem_union.1 hw').resolve_right k.2) ne t ht r hr h
  · by_cases ne : w = w'
    · subst ne; rw [h] at h'; exact lt_irrefl _ h'
    by_cases k : w ∈ E ∨ w' ∈ E
    · exact absurd (sep w hw w' hw' ne k _ _ h.le) (not_lt.2 h'.le)
    · push Not at k
      exact hs.A2rim w ((Finset.mem_union.1 hw).resolve_right k.1) w' ((Finset.mem_union.1 hw').resolve_right k.2) t ht r hr h h'
  · rcases Finset.mem_union.1 hw with h | h
    · exact hs.A3 w h
    · intro e he
      refine rig w h e fun p q hpq => ?_
      obtain ⟨⟨a0, a⟩, b0, b⟩ := box w h _ _ hpq.le
      have p0 : 0 ≤ p := by have : (0 : ℝ) ≤ p := (Nat.cast_nonneg n1).trans a0
                            exact_mod_cast this
      have q0 : 0 ≤ q := by have : (0 : ℝ) ≤ q := (Nat.cast_nonneg m1).trans b0
                            exact_mod_cast this
      lift p to ℕ using p0
      lift q to ℕ using q0
      simp only [Int.cast_natCast] at *
      obtain ⟨t, ht, e1, hq⟩ := cell a b
      have := he t ht q hq (by rw [e1]; exact hpq)
      rw [e1] at this; exact this

/-- as `same_caps`, with the whole function -/
theorem same_cap_fun (hs : System N1 M1 Y C₁) (hs' : System N1 M1 Y C₁')
    {σ : Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁) ≃ Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁')} (h : PU6.IsProjIso (pp hs) (pp hs') σ)
    (fixed : ∀ q, σ (mark N1 M1 Y _ q) = mark N1 M1 Y _ q) {w : Ell} (hw : w ∈ C₁) : ∃ w' ∈ C₁', ∃ k : ℝ, 0 < k ∧ ∀ y s, w.F y s = k * w'.F y s := by
  classical
  have hwC : w ∈ CC N1 M1 Y C₁ := Finset.mem_union_right _ hw
  obtain ⟨la, mu, -⟩ := hs.caps w hw
  obtain ⟨k, hk, E⟩ := same_functions hs hs' h fixed (.inr (.inr ⟨w, hwC⟩))
  generalize σ (.inr (.inr ⟨w, hwC⟩)) = j at E
  rcases j with t | r | ⟨w', hw'⟩
  · exfalso
    have a0 := E 0 0; have a1 := E 0 1; have a2 := E 0 (-1)
    simp only [fun_, Ell.F] at a0 a1 a2
    nlinarith
  · exfalso
    have a0 := E 0 0; have a1 := E 1 0; have a2 := E (-1) 0
    simp only [fun_, Ell.F] at a0 a1 a2
    nlinarith
  · have E : ∀ y s, w.F y s = k * w'.F y s := E
    rcases Finset.mem_union.1 hw' with h0 | h1
    · exfalso
      have h0' : w' ∈ CC N1 M1 Y C₁ := Finset.mem_union_left _ h0
      obtain ⟨t, ht, r, hr, neg⟩ := hs.A2hole w hw
      have neg' : w'.F (col N1 Y t) (row r) < 0 := by
        rw [E] at neg; by_contra hc; push Not at hc; nlinarith [mul_nonneg hk.le hc]
      by_cases ew : w = w'
      · subst ew
        obtain ⟨c, hc⟩ := mem_C0.1 h0
        have := (kapEquiv hs).injective (a₁ := .inl ⟨w, hw⟩) (a₂ := .inr c) (Subtype.ext hc.symm)
        cases this
      · exact (g1 hs).2.1 w hwC w' h0' ew t ht r hr ⟨neg, neg'⟩
    · exact ⟨w', h1, k, hk, E⟩

theorem c0_disj (hs : System N1 M1 Y C₁) : Disjoint (C0 N1 M1 Y) C₁ := by
  classical
  rw [Finset.disjoint_left]
  intro w h0 hw
  obtain ⟨c, hc⟩ := mem_C0.1 h0
  have := (kapEquiv hs).injective (a₁ := .inl ⟨w, hw⟩) (a₂ := .inr c) (Subtype.ext hc.symm)
  cases this

/-- two caps with the same function are equal -/
theorem ell_ext {w w' : Ell} (h : ∀ y s, w.F y s = w'.F y s) (h1 : 0 < w.la) (h2 : 0 < w.mu) : w = w' := by
  obtain ⟨c1, c2⟩ := ell_eq (w := w) (w' := w') (k := 1) (fun y s => by rw [h, one_mul]) h1 h2
  have a0 := h 0 0; have a1 := h 1 0; have a2 := h (-1) 0; have a3 := h 0 1; have a4 := h 0 (-1)
  simp only [Ell.F] at a0 a1 a2 a3 a4
  have b1 : w.la = w'.la := by linear_combination (a1 + a2 - 2 * a0) / 2
  have b2 : w.mu = w'.mu := by linear_combination (a3 + a4 - 2 * a0) / 2
  have b3 : w.rho = w'.rho := by rw [c1, c2, b1, b2] at a0; linarith
  cases w; cases w'
  exact Ell.mk.injEq .. |>.mpr ⟨b1, b2, b3, c1, c2⟩

/-- the cap moved by `(p,q)` -/
noncomputable def tr (p q : ℕ) (w : Ell) : Ell := ⟨w.la, w.mu, w.rho, w.c + p, w.d + q⟩

theorem tr_F (p q : ℕ) (w : Ell) (x z : ℝ) : (tr p q w).F x z = w.F (x - p) (z - q) := by simp only [tr, Ell.F]; ring

/-- the centre of square number `k` -/
def cx (n1 r s k : ℕ) : ℕ := n1 + 2 * r + 5 * r * (k % s)
def cz (m1 r s k : ℕ) : ℕ := m1 + 2 * r + 5 * r * (k / s)

theorem near {r a b : ℕ} {x n : ℝ} (hr : 0 < r) (h : |x - ((n + 2 * r + 5 * r * a : ℝ))| < 2 * r) (h' : |x - ((n + 2 * r + 5 * r * b : ℝ))| < 2 * r) : a = b := by
  have R : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  obtain ⟨h3, h4⟩ := abs_lt.1 h'
  have k1 : (a : ℝ) < b + 1 := by
    by_contra hc; push Not at hc
    nlinarith
  have k2 : (b : ℝ) < a + 1 := by
    by_contra hc; push Not at hc
    nlinarith
  have k1 : a < b + 1 := by exact_mod_cast k1
  have k2 : b < a + 1 := by exact_mod_cast k2
  omega

theorem dense (K : Subfield ℝ) (hK : FiniteDimensional ℚ K) : ∃ a : ℕ, ∀ r s : ℕ, 0 < r → ∃ B : ℕ, B ≤ a + 120 * (r * s) ∧ ∀ M : ℕ, M ≤ s * s → ∀ P : Finset Ell, (∀ w ∈ P, Pool.Nice r w) →
    ∃ (I : (Fin M → P) → Type) (_ : ∀ f, Fintype (I f)) (v : ∀ f, I f → Fin 4 → ℝ),
      (∀ f, Challenge.IsPolytope (v f) ∧ Challenge.ProjectivelyUnique (v f) ∧ Fintype.card (I f) = B + M ∧
        ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v f) L ↔ K ≤ L) ∧
      ∀ f₀, Nat.card {f // Challenge.CombEquiv (v f₀) (v f)} ≤ (B + M) ^ 8 := by
  classical
  obtain ⟨S, Bs, fin, ok, fix, fld⟩ := base K hK
  obtain ⟨H, hH⟩ := PT4.Fld.list_bound S (fun w => w.rho / w.mu + 1)
  obtain ⟨R0, hR⟩ := PT4.Fld.list_bound S (fun w => w.rho / w.la + 1 + w.c)
  obtain ⟨lo, hlo⟩ := fin.bddBelow
  obtain ⟨up, hup⟩ := fin.bddAbove
  obtain ⟨T0, hT⟩ := exists_nat_gt (-lo)
  obtain ⟨U0, hU⟩ := exists_nat_gt up
  let X := XX fin T0
  let C := PP S H T0
  have sys : ∀ N0 : ℕ, 1 ≤ N0 → System (N0 + R0 + T0 + U0) (2 * S.length * H + N0) X C := fun N0 h =>
    placementE fin ok fix N0 h H R0 T0 U0 hH hR (fun x hx => by linarith [hlo hx]) fun x hx => by linarith [hup hx]
  let n1 := 1 + R0 + T0 + U0
  let m1 := 2 * S.length * H + 1
  refine ⟨12 * (n1 + m1 + X.card + 110) + C.card, fun r s hr => ?_⟩
  let N1 := 5 * r * s + 1 + R0 + T0 + U0
  let M1 := 2 * S.length * H + (5 * r * s + 1)
  have hs0 : System N1 M1 X C := sys _ (by omega)
  let B := nn N1 X + mm M1 + (C0 N1 M1 X).card + C.card
  have rs : 5 * r * s = 5 * (r * s) := by ring
  refine ⟨B, ?_, fun M hM P hP => ?_⟩
  · have h2 := card_C0 N1 M1 X
    have e1 : nn N1 X ≤ N1 + X.card + 101 := by simp only [nn]; omega
    have e2 : mm M1 ≤ M1 + 101 := by simp only [mm]; omega
    have e3 : N1 = n1 + 5 * (r * s) := by simp only [N1, n1]; omega
    have e4 : M1 = m1 + 5 * (r * s) := by simp only [M1, m1]; omega
    simp only [B]; omega
  have R : (0 : ℝ) < r := by exact_mod_cast hr
  let ce : Fin M → P → Ell := fun k w => tr (cx n1 r s k) (cz m1 r s k) w.1
  let E : (Fin M → P) → Finset Ell := fun f => Finset.univ.image fun k => ce k (f k)
  have memE : ∀ f w, w ∈ E f → ∃ k, ce k (f k) = w := fun f w h => by
    obtain ⟨k, -, h⟩ := Finset.mem_image.1 h; exact ⟨k, h⟩
  have spos : ∀ k : Fin M, 0 < s := fun k => by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · exact absurd k.2 (by omega)
    · exact h
  have region : ∀ k (w : P) (x z : ℝ), (ce k w).F x z ≤ 0 → |x - (n1 + 2 * r + 5 * r * ((k % s : ℕ) : ℝ))| < 2 * r ∧ |z - (m1 + 2 * r + 5 * r * ((k / s : ℕ) : ℝ))| < 2 * r := by
    intro k w x z h
    simp only [ce, tr_F] at h
    have := (hP w.1 w.2).box _ _ h
    simp only [cx, cz] at this
    push_cast at this ⊢
    exact this
  have centre : ∀ k (w : P), (ce k w).F (cx n1 r s k) (cz m1 r s k) = -1 := by
    intro k w; simp only [ce, tr_F, sub_self]; exact (hP w.1 w.2).zero
  have same : ∀ {k k' : Fin M} {w w' : P} {x z : ℝ}, (ce k w).F x z ≤ 0 → (ce k' w').F x z ≤ 0 → k = k' := by
    intro k k' w w' x z h h'
    obtain ⟨a1, a2⟩ := region k w x z h
    obtain ⟨b1, b2⟩ := region k' w' x z h'
    have e1 := near hr a1 b1
    have e2 := near hr a2 b2
    refine Fin.ext ?_
    rw [← Nat.mod_add_div k s, ← Nat.mod_add_div k' s, e1, e2]
  have boxE : ∀ k (w : P) (x z : ℝ), (ce k w).F x z ≤ 0 → ((n1 : ℝ) ≤ x ∧ x < N1) ∧ (m1 : ℝ) ≤ z ∧ z < M1 := by
    intro k w x z h
    obtain ⟨a1, a2⟩ := region k w x z h
    obtain ⟨a3, a4⟩ := abs_lt.1 a1
    obtain ⟨a5, a6⟩ := abs_lt.1 a2
    have c1 : (k % s : ℕ) + 1 ≤ s := Nat.mod_lt _ (spos k)
    have c2 : (k / s : ℕ) + 1 ≤ s := Nat.div_lt_of_lt_mul (lt_of_lt_of_le k.2 hM)
    have c1 : ((k % s : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast c1
    have c2 : ((k / s : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast c2
    have n1' : (N1 : ℝ) = n1 + 5 * r * s := by simp only [N1, n1]; push_cast; ring
    have m1' : (M1 : ℝ) = m1 + 5 * r * s := by simp only [M1, m1]; push_cast; ring
    have d1 := mul_le_mul_of_nonneg_left c1 R.le
    have d2 := mul_le_mul_of_nonneg_left c2 R.le
    have d3 : (0 : ℝ) ≤ r * ((k % s : ℕ) : ℝ) := by positivity
    have d4 : (0 : ℝ) ≤ r * ((k / s : ℕ) : ℝ) := by positivity
    refine ⟨⟨by linarith, ?_⟩, by linarith, ?_⟩
    · rw [n1']; linarith
    · rw [m1']; linarith
  have small : ∀ w ∈ C, ∀ x z : ℝ, (n1 : ℝ) ≤ x ∨ (m1 : ℝ) ≤ z → 0 < w.F x z := (sys 1 le_rfl).A1
  have hs : ∀ f, System N1 M1 X (C ∪ E f) := by
    intro f
    refine extend (n1 := n1) (m1 := m1) hs0 small (E f) (fun w hw => ?_) (fun w hw x z h => ?_) (fun w hw => ?_) (fun w hw w' hw' ne x z h => ?_) fun w hw e he => ?_
    · obtain ⟨k, rfl⟩ := memE f w hw
      exact ⟨(hP _ (f k).2).la, (hP _ (f k).2).mu, (hP _ (f k).2).rho⟩
    · obtain ⟨k, rfl⟩ := memE f w hw
      exact boxE k _ x z h
    · obtain ⟨k, rfl⟩ := memE f w hw
      exact ⟨_, _, by rw [centre]; norm_num⟩
    · obtain ⟨k, rfl⟩ := memE f w hw
      obtain ⟨k', rfl⟩ := memE f w' hw'
      by_contra hc
      exact ne (by rw [same h (not_lt.1 hc)])
    · obtain ⟨k, rfl⟩ := memE f w hw
      generalize hp : cx n1 r s k = p at *
      generalize hq : cz m1 r s k = q at *
      obtain ⟨t, ht⟩ := (hP _ (f k).2).rigid ![e 0 + e 1 * p + e 2 * p ^ 2 + e 3 * q + e 4 * q ^ 2, e 1 + 2 * p * e 2, e 2, e 3 + 2 * q * e 4, e 4] fun m n h => by
        have := he (m + p) (n + q) (by simp only [ce, tr_F, hp, hq]; push_cast; rw [add_sub_cancel_right, add_sub_cancel_right]; exact h)
        simp only [ev] at this ⊢
        simp only [Matrix.cons_val]
        push_cast at this
        linear_combination this
      refine ⟨t, fun y s' => ?_⟩
      have := ht (y - p) (s' - q)
      simp only [ce, tr_F, hp, hq]
      rw [← this]
      simp only [ev, Matrix.cons_val]; ring
  have cardE : ∀ f, (E f).card = M := by
    intro f
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro k k' h
    have h : ce k (f k) = ce k' (f k') := h
    exact same (w := f k) (w' := f k') (x := cx n1 r s k) (z := cz m1 r s k) (by rw [centre]; norm_num) (by rw [← h, centre]; norm_num)
  have dCE : ∀ f, Disjoint C (E f) := by
    intro f
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨k, rfl⟩ := memE f w h2
    have h3 : (ce k (f k)).F (cx n1 r s k) (cz m1 r s k) ≤ 0 := by rw [centre]; norm_num
    exact absurd (small _ h1 _ _ (Or.inl (boxE k _ _ _ h3).1.1)) (not_lt.2 h3)
  have card : ∀ f, Fintype.card (Name (nn N1 X) (mm M1) (CC N1 M1 X (C ∪ E f))) = B + M := by
    intro f
    have h1 : (CC N1 M1 X (C ∪ E f)).card = (C0 N1 M1 X).card + (C.card + M) := by
      rw [CC, Finset.card_union_of_disjoint (c0_disj (hs f)), Finset.card_union_of_disjoint (dCE f), cardE]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    rw [h1]; simp only [B]; omega
  refine ⟨fun f => Name (nn N1 X) (mm M1) (CC N1 M1 X (C ∪ E f)), fun f => inferInstance, fun f => pp (hs f), fun f => ?_, fun f₀ => ?_⟩
  · obtain ⟨h1, h2, -, h4⟩ := pp_props (hs f)
    refine ⟨h1, h2, card f, fun L => ?_⟩
    rw [h4 L, ← fld T0 L]
    constructor
    · exact fun h b hb hk => h _ ((mem_XX _ _ _).2 ⟨b, hb, hk, rfl⟩)
    · intro h y hy
      obtain ⟨b, hb, hk, rfl⟩ := (mem_XX _ _ _).1 hy
      exact h b hb hk
  · let F := {f // Challenge.CombEquiv (pp (hs f₀)) (pp (hs f))}
    have maps : ∀ f : F, ∃ σ, PU6.IsCombIso (pp (hs f.1)) (pp (hs f₀)) σ := fun f => PT4.Cap.Cnt.ce_symm f.2
    choose σ hσ using maps
    have inj : Function.Injective (fun f : F => fun q => σ f (mark N1 M1 X _ q)) := by
      intro f f' e
      let ρ := (σ f).trans (σ f').symm
      have hρ : PU6.IsCombIso (pp (hs f.1)) (pp (hs f'.1)) ρ := PT4.G.comb_trans (hσ f) (PT4.G.comb_symm (hσ f'))
      have fixed : ∀ q, ρ (mark N1 M1 X _ q) = mark N1 M1 X _ q := fun q =>
        (congrArg (σ f').symm (congrFun e q)).trans ((σ f').symm_apply_apply _)
      have pr := (pp_props (hs f.1)).2.1 _ _ (pp_props (hs f'.1)).1 ρ hρ
      refine Subtype.ext (funext fun k => ?_)
      obtain ⟨w', hw', t, ht, eq⟩ := same_cap_fun (hs f.1) (hs f'.1) pr fixed (w := ce k (f.1 k)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
      have at0 := eq (cx n1 r s k) (cz m1 r s k)
      rw [centre] at at0
      have neg : w'.F (cx n1 r s k) (cz m1 r s k) ≤ 0 := by
        by_contra hc; push Not at hc; nlinarith [mul_pos ht hc]
      rcases Finset.mem_union.1 hw' with h | h
      · exact absurd (small _ h _ _ (Or.inl (boxE k (f.1 k) _ _ (by rw [centre]; norm_num)).1.1)) (not_lt.2 neg)
      · obtain ⟨k', rfl⟩ := memE _ _ h
        obtain rfl : k = k' := same (x := cx n1 r s k) (z := cz m1 r s k) (w := f.1 k) (by rw [centre]; norm_num) neg
        rw [centre] at at0
        obtain rfl : t = 1 := by linarith
        refine Subtype.ext (ell_ext (fun y s' => ?_) (hP _ (f.1 k).2).la (hP _ (f.1 k).2).mu)
        have := eq (y + cx n1 r s k) (s' + cz m1 r s k)
        simp only [ce, tr_F, add_sub_cancel_right, one_mul] at this
        exact this
    rw [Nat.card_eq_fintype_card]
    refine (Fintype.card_le_of_injective _ inj).trans ?_
    rw [Fintype.card_fun]
    have e8 : Fintype.card (Fin 4 ⊕ Fin 4) = 8 := by simp
    rw [e8]
    exact (Nat.pow_le_pow_left (card f₀).le 8)

end UniquePolytopes.Strength.Dense

#print axioms UniquePolytopes.Strength.Dense.dense
