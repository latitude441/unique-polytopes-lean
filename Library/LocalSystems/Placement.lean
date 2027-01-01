/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalSystems.Caps
public import Library.LocalSystems.LocalCorrespondence

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The choice of the rows

HAND PROOF. Let finitely many caps w_κ with the centre row 0 be given, and let their columns lie in the set of all columns. If w_κ(x, z) ≤ 0, then μ z² ≤ ρ, so |z| < H for one natural number H. We move the cap number i to the centre row (2i+1)H. Then the regions w ≤ 0 have disjoint projections to the axis of the rows, they are in the rows between 0 and 2nH, and w > 0 in the row 0.
So (A1), (A2), (A3) and (A5) hold if the caps are positive for x ≤ 0 and for x ≥ N₁, have a hole cell in the centre row, and are rigid for the columns and all integer rows.
The chord cap with free row distances is rigid: a function f(x) + g(z) that is 0 at the eight cells has f(x₁) = f(x₂) and g(d+1) = g(d-1), so f = a(x-c)² + const and g = b(z-d)² + const, and the two values at x₁ and x₃ give b(B²-1) = aδ. The square cap: the same with b₃² - b₂² = e and with Δ in place of δ.
With c = (x₁+x₂)/2 and s = x₂ - c the chord cap is positive for |x-c| ≥ 2s, since B²/(B²-1) ≤ 4/3. The square cap is positive for |x - h - r/2| ≥ 3r, since b₂² ≤ 2e and Δ ≤ 2r².

FIDELITY. `System` and `A5` are the definitions of an arithmetic system and of (A5). (A4) is a hypothesis here; it is proved for the special system later. -/

open PT4.Arith PT4.PapLay

namespace PT4.LocSys

/-- the cap with the centre row d -/
def mv (w : Ell) (d : ℝ) : Ell := ⟨w.la, w.mu, w.rho, w.c, d⟩

/-- the conditions on a cap with free centre row -/
structure Okc (S : Set ℝ) (N : ℝ) (w : Ell) : Prop where
  cap : IsCap w
  pos : ∀ d x z : ℝ, x ≤ 0 ∨ N ≤ x → 0 < (mv w d).F x z
  hole : ∃ x ∈ S, ∀ d : ℝ, (mv w d).F x d < 0
  rig : ∀ (d : ℤ) (e : Fin 5 → ℝ), (∀ x ∈ S, ∀ z : ℤ, (mv w d).F x z = 0 → ev e x z = 0) → ∃ k : ℝ, ∀ y s : ℝ, ev e y s = k * (mv w d).F y s

theorem mv_row {w : Ell} (h : IsCap w) {H : ℕ} (hH : w.rho / w.mu + 1 ≤ H) {d x z : ℝ} (hz : (mv w d).F x z ≤ 0) : |z - d| < H := by
  have m := h.2.1
  have a : w.mu * (z - d) ^ 2 ≤ w.rho := by
    simp only [mv, Ell.F] at hz; nlinarith [mul_nonneg h.1.le (sq_nonneg (x - w.c))]
  have b : (z - d) ^ 2 ≤ w.rho / w.mu := by rw [le_div_iff₀ m]; linarith
  by_contra k
  rw [not_lt] at k
  have r0 : 0 < w.rho / w.mu := div_pos h.2.2 m
  have : (1 : ℝ) ≤ |z - d| := by linarith
  rw [← sq_abs] at b
  nlinarith

/-- THE PLACEMENT: (A1), (A2), (A3), (A5) for finitely many caps; the caps of different indices are different, so there are as many caps as indices -/
theorem place {κ : Type} [Finite κ] {N1 : ℕ} {Y : Finset ℝ} (hN : 1 ≤ N1) (hY : ∀ y ∈ Y, 0 < y ∧ y < N1 ∧ ∀ k : ℤ, y ≠ k) (w : κ → Ell) (ok : ∀ i, Okc (ColS N1 Y) N1 (w i)) :
    ∃ (M1 : ℕ) (d : κ → ℤ) (C₁ : Finset Ell), (∀ v, v ∈ C₁ ↔ ∃ i, mv (w i) (d i) = v) ∧ C₁.card = Nat.card κ ∧ (∀ i, ∀ x : ℝ, ∀ z : ℤ, (mv (w i) (d i)).F x z ≤ 0 → (z : ℝ) ∈ RowS M1) ∧
      A5 N1 M1 Y C₁ ∧ (A4 N1 M1 Y C₁ → System N1 M1 Y C₁) := by
  classical
  haveI := Fintype.ofFinite κ
  obtain ⟨H, hH⟩ : ∃ H : ℕ, ∀ i, (w i).rho / (w i).mu + 1 ≤ H := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun i => (w i).rho / (w i).mu + 1).bddAbove
    obtain ⟨H, h⟩ := exists_nat_ge M
    exact ⟨H, fun i => (hM ⟨i, rfl⟩).trans h⟩
  let n := Fintype.card κ
  let q : κ → ℕ := fun i => Fintype.equivFin κ i
  have qn : ∀ i, q i + 1 ≤ n := fun i => (Fintype.equivFin κ i).isLt
  have qi : ∀ {i j}, q i = q j → i = j := fun h => (Fintype.equivFin κ).injective (Fin.ext h)
  let d : κ → ℤ := fun i => (2 * (q i : ℤ) + 1) * H
  let M1 : ℕ := 2 * n * H + 1
  let C₁ : Finset Ell := Finset.univ.image fun i => mv (w i) (d i)
  have hg : PT4.Arith.Good N1 Y := hY
  have mem : ∀ v, v ∈ C₁ ↔ ∃ i, mv (w i) (d i) = v := fun v => by simp [C₁]
  have H0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have rowb : ∀ i, ∀ x z : ℝ, (mv (w i) (d i)).F x z ≤ 0 → |z - d i| < H := fun i x z h => mv_row (ok i).cap (hH i) h
  have hd : ∀ i, (d i : ℝ) = (2 * (q i : ℝ) + 1) * H := fun i => by simp [d]
  have lohi : ∀ i, ∀ x z : ℝ, (mv (w i) (d i)).F x z ≤ 0 → 2 * (q i : ℝ) * H < z ∧ z < (2 * (q i : ℝ) + 2) * H := fun i x z h => by
    have := abs_lt.1 (rowb i x z h); rw [hd] at this; constructor <;> nlinarith [this.1, this.2]
  have up : ∀ i, (2 * (q i : ℝ) + 2) * H ≤ 2 * n * H := fun i => by
    have : (q i : ℝ) + 1 ≤ n := by exact_mod_cast qn i
    nlinarith
  have rows : ∀ i, ∀ x : ℝ, ∀ z : ℤ, (mv (w i) (d i)).F x z ≤ 0 → (z : ℝ) ∈ RowS M1 := fun i x z h => by
    obtain ⟨a, b⟩ := lohi i x z h
    have a' : (0 : ℝ) < z := lt_of_le_of_lt (by positivity) a
    have b' : (z : ℝ) < 2 * n * H := b.trans_le (up i)
    have a2 : 0 < z := by exact_mod_cast a'
    have b2 : z < 2 * n * H := by exact_mod_cast b'
    refine ⟨z.toNat, ?_, ?_⟩
    · have : (z.toNat : ℤ) < 2 * n * H := by rw [Int.toNat_of_nonneg a2.le]; exact b2
      have : z.toNat < 2 * n * H := by exact_mod_cast this
      simp only [mm, M1]; omega
    · simp only [row]; rw [← Int.cast_natCast, Int.toNat_of_nonneg a2.le]
  have dis : ∀ i j, i ≠ j → ∀ x x' z : ℝ, (mv (w i) (d i)).F x z ≤ 0 → 0 < (mv (w j) (d j)).F x' z := fun i j ij x x' z h => by
    by_contra k
    obtain ⟨a, b⟩ := lohi i x z h
    obtain ⟨a', b'⟩ := lohi j x' z (not_lt.1 k)
    rcases lt_or_gt_of_ne (fun e => ij (qi e)) with e | e
    · have : (q i : ℝ) + 1 ≤ q j := by exact_mod_cast e
      nlinarith
    · have : (q j : ℝ) + 1 ≤ q i := by exact_mod_cast e
      nlinarith
  have inj : Function.Injective fun i => mv (w i) (d i) := fun i j h => by
    by_contra ij
    obtain ⟨x, -, hx⟩ := (ok i).hole
    have a := hx (d i)
    have b := dis i j ij x x (d i) a.le
    have h : mv (w i) (d i) = mv (w j) (d j) := h
    rw [← h] at b
    exact lt_asymm a b
  have crd : C₁.card = Nat.card κ := by rw [Nat.card_eq_fintype_card, Finset.card_image_of_injective _ inj, Finset.card_univ]
  refine ⟨M1, d, C₁, mem, crd, rows, ⟨?_, ?_, ?_⟩, fun a4 => ⟨hN, by simp only [M1]; omega, hY, ?_, ?_, ?_, ?_, ?_, ?_, a4⟩⟩
  · intro v hv v' hv' ne
    obtain ⟨i, rfl⟩ := (mem v).1 hv
    obtain ⟨j, rfl⟩ := (mem v').1 hv'
    rw [Set.disjoint_left]
    rintro z ⟨x, hx⟩ ⟨x', hx'⟩
    exact absurd (dis i j (fun e => ne (by rw [e])) x x' z hx) (not_lt.2 hx')
  · intro v hv r _
    obtain ⟨i, rfl⟩ := (mem v).1 hv
    refine (ok i).pos _ _ _ (Or.inl ?_)
    obtain ⟨s, hs, es⟩ := col_surj hg (x := ((0 : ℕ) : ℝ)) (Or.inr ⟨0, by omega, rfl⟩)
    rcases Nat.eq_zero_or_pos s with e | e
    · rw [e] at es; rw [es]; simp
    · have := col_mono hg e hs; rw [es] at this; simpa using this.le
  · intro v hv t _
    obtain ⟨i, rfl⟩ := (mem v).1 hv
    by_contra k
    have := (lohi i _ _ (not_lt.1 k)).1
    simp only [row, Nat.cast_zero] at this
    exact absurd this (not_lt.2 (by positivity))
  · intro v hv
    obtain ⟨i, rfl⟩ := (mem v).1 hv
    exact (ok i).cap
  · intro v hv x z h
    obtain ⟨i, rfl⟩ := (mem v).1 hv
    rcases h with h | h
    · exact (ok i).pos _ _ _ (Or.inr h)
    · by_contra k
      have := (lohi i _ _ (not_lt.1 k)).2.trans_le (up i)
      simp only [M1] at h; push_cast at h; linarith
  · intro v hv
    obtain ⟨i, rfl⟩ := (mem v).1 hv
    obtain ⟨x, ⟨t, ht, rfl⟩, hx⟩ := (ok i).hole
    obtain ⟨r, hr, er⟩ := rows i _ (d i) (hx _).le
    exact ⟨t, ht, r, hr, by rw [er]; exact hx _⟩
  · intro v hv v' hv' ne t _ r _ h
    obtain ⟨i, rfl⟩ := (mem v).1 hv
    obtain ⟨j, rfl⟩ := (mem v').1 hv'
    exact absurd (dis i j (fun e => ne (by rw [e])) _ (col N1 Y t) _ h.1.le) (not_lt.2 h.2.le)
  · intro v hv v' hv' t _ r _ h h'
    obtain ⟨i, rfl⟩ := (mem v).1 hv
    obtain ⟨j, rfl⟩ := (mem v').1 hv'
    by_cases e : i = j
    · subst e; rw [h] at h'; exact lt_irrefl _ h'
    · exact absurd (dis i j e _ (col N1 Y t) _ h.le) (not_lt.2 h'.le)
  · intro v hv e he
    obtain ⟨i, rfl⟩ := (mem v).1 hv
    refine (ok i).rig (d i) e fun x hx z hz => ?_
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨r, hr, er⟩ := rows i _ z hz.le
    rw [← er] at hz ⊢
    exact he t ht r hr hz

/-! ## The two kinds of caps -/

theorem chordB_ok {S : Set ℝ} {N x₁ x₂ x₃ x₄ : ℝ} {B : ℕ} (h13 : x₁ < x₃) (h34 : x₃ < x₄) (hs : x₁ + x₂ = x₃ + x₄) (hB : 2 ≤ B) (c₁ : x₁ ∈ S) (c₂ : x₂ ∈ S) (c₃ : x₃ ∈ S)
    (lo : x₂ < 3 * x₁) (hi : 3 * x₂ - x₁ < 2 * N) : Okc S N (chordB x₁ x₂ x₄ 0 B) := by
  have δ0 := chord_pos h13 h34 hs
  have B2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have B1 : (1 : ℝ) < B := by linarith
  have K0 : (0 : ℝ) < (B : ℝ) ^ 2 - 1 := by nlinarith
  have e : ∀ d : ℝ, mv (chordB x₁ x₂ x₄ 0 B) d = chordB x₁ x₂ x₄ d B := fun d => rfl
  have s0 : 0 < x₂ - (x₁ + x₂) / 2 := by linarith
  refine ⟨⟨one_pos, div_pos δ0 K0, ?_⟩, fun d x z h => ?_, ⟨x₃, c₃, fun d => chordB_hole h13 h34 hs B1⟩, fun d f hf => ?_⟩
  · show 0 < (x₄ - (x₁ + x₂) / 2) ^ 2 + _ / _ * (B : ℝ) ^ 2
    have := mul_pos (div_pos δ0 K0) (by positivity : (0 : ℝ) < (B : ℝ) ^ 2)
    nlinarith [sq_nonneg (x₄ - (x₁ + x₂) / 2)]
  · rw [e, chordB_F]
    set c := (x₁ + x₂) / 2 with hc
    set δ := (x₂ - c) ^ 2 - (x₄ - c) ^ 2 with hδ
    have k0 := div_pos δ0 K0
    have k1 : δ / ((B : ℝ) ^ 2 - 1) * (B : ℝ) ^ 2 ≤ 4 / 3 * δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ K0]; nlinarith [mul_nonneg δ0.le (by nlinarith : (0 : ℝ) ≤ (B : ℝ) ^ 2 - 4)]
    have k2 := mul_nonneg k0.le (sq_nonneg (z - d))
    have δ1 : δ ≤ (x₂ - c) ^ 2 := by nlinarith [sq_nonneg (x₄ - c)]
    have far : 4 * (x₂ - c) ^ 2 < (x - c) ^ 2 := by
      rcases h with h | h
      · nlinarith [show 0 < c - x - 2 * (x₂ - c) by linarith, show 0 < c - x + 2 * (x₂ - c) by linarith]
      · nlinarith [show 0 < x - c - 2 * (x₂ - c) by linarith, show 0 < x - c + 2 * (x₂ - c) by linarith]
    nlinarith
  · rw [e] at hf ⊢
    have nm := chordB_named (d := (d : ℝ)) (B := (B : ℝ)) hs B1
    have a1 := hf x₁ c₁ (d + 1) (nm _ _ (Or.inl ⟨Or.inl rfl, Or.inl (by push_cast; ring)⟩))
    have a2 := hf x₁ c₁ (d - 1) (nm _ _ (Or.inl ⟨Or.inl rfl, Or.inr (by push_cast; ring)⟩))
    have a3 := hf x₂ c₂ (d + 1) (nm _ _ (Or.inl ⟨Or.inr rfl, Or.inl (by push_cast; ring)⟩))
    have a4 := hf x₃ c₃ (d + B) (nm _ _ (Or.inr ⟨Or.inl rfl, Or.inl (by push_cast; ring)⟩))
    simp only [ev] at a1 a2 a3 a4
    push_cast at a1 a2 a3 a4
    have z3 : f 3 = -2 * d * f 4 := by linear_combination (a1 - a2) / 2
    have x12 : x₁ - x₂ ≠ 0 := by intro h; linarith
    have z1 : f 1 = -(x₁ + x₂) * f 2 := mul_left_cancel₀ x12 (by linear_combination a1 - a3)
    have x4' : x₄ = x₁ + x₂ - x₃ := by linarith
    have z4 : f 4 * ((B : ℝ) ^ 2 - 1) = f 2 * ((x₂ - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2) := by
      rw [z3, z1] at a1 a4; rw [x4']; linear_combination a4 - a1
    have z4' : f 4 = f 2 * (((x₂ - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2) / ((B : ℝ) ^ 2 - 1)) := by rw [← mul_div_assoc, eq_div_iff K0.ne', z4]
    refine ⟨f 2, fun y s => ?_⟩
    rw [chordB_F]
    have z0 : f 0 = -(f 1 * x₁ + f 2 * x₁ ^ 2 + f 3 * (d + 1) + f 4 * (d + 1) ^ 2) := by linear_combination a1
    simp only [ev]
    rw [z0, z3, z1]
    linear_combination z4 + ((s - d) ^ 2 - (B : ℝ) ^ 2) * z4'

theorem squareB_ok {S : Set ℝ} {N p h : ℝ} {μ ν : ℤ} (hp : 2 < p) (h0 : 0 < ν) (h1 : 2 * ν < μ) (h2 : μ < 3 * ν) (c₁ : h - 1 ∈ S) (c₂ : h + p ^ 2 / 2 + 1 ∈ S) (c₃ : h + p + 1 ∈ S)
    (lo : 3 * p ^ 2 ≤ h) (hi : h + 2 * p ^ 2 ≤ N) : Okc S N (squareB p h 0 μ ν) := by
  obtain ⟨-, -, -, b4, b5, b6⟩ := b_facts h0 h1 h2
  have Δ0 := delta_pos hp
  have e : ∀ d : ℝ, mv (squareB p h 0 μ ν) d = squareB p h d μ ν := fun d => rfl
  have e0 : (0 : ℝ) < eN μ ν := by exact_mod_cast b6
  have k0 := div_pos e0 Δ0
  have b20 : (0 : ℝ) < b2 μ ν := by have : 0 < b2 μ ν := by simp only [b2]; positivity
                                    exact_mod_cast this
  refine ⟨⟨k0, one_pos, ?_⟩, fun d x z hx => ?_, ⟨h + p + 1, c₃, fun d => squareB_hole hp h0 h1 h2⟩, fun d f hf => ?_⟩
  · show 0 < (eN μ ν : ℝ) / _ * (p ^ 2 / 2 / 2 + 1) ^ 2 + (b2 μ ν : ℝ) ^ 2
    have := mul_nonneg k0.le (sq_nonneg (p ^ 2 / 2 / 2 + 1)); nlinarith [pow_pos b20 2]
  · rw [e, squareB_F]
    have be : (b2 μ ν : ℝ) ^ 2 ≤ 2 * eN μ ν := by
      have : b2 μ ν ^ 2 ≤ 2 * eN μ ν := by
        simp only [b2, eN]
        obtain ⟨a, rfl⟩ : ∃ a, μ = 2 * ν + a := ⟨μ - 2 * ν, by ring⟩
        have a0 : 0 < a := by linarith
        have a1 : 0 < ν - a := by linarith
        have q1 := mul_pos h0 a0; have q2 := mul_pos h0 a1; have q3 := mul_pos a0 a1
        nlinarith [mul_pos q1 q1, mul_pos q2 q2, mul_pos q1 q2, mul_pos q1 q3, mul_pos q2 q3, mul_pos (mul_pos h0 h0) (mul_pos h0 h0), mul_pos (mul_pos h0 h0) q1, mul_pos (mul_pos h0 h0) q2]
      exact_mod_cast this
    have p4 : 4 < p ^ 2 := by nlinarith
    have Δ1 : (p + 2) * (p ^ 2 / 2 - p) ≤ (p ^ 2) ^ 2 / 2 := by nlinarith [mul_pos (by linarith : 0 < p - 2) (by linarith : 0 < p), mul_pos (mul_pos (by linarith : 0 < p - 2) (by linarith : 0 < p)) (by linarith : 0 < p)]
    have far : (p ^ 2 / 2 / 2 + 1) ^ 2 + 2 * ((p + 2) * (p ^ 2 / 2 - p)) < (x - (h + p ^ 2 / 2 / 2)) ^ 2 := by
      have a : (p ^ 2 / 2 / 2 + 1) ^ 2 ≤ (p ^ 2) ^ 2 / 4 := by nlinarith
      have b : (3 / 2 * p ^ 2) ^ 2 < (x - (h + p ^ 2 / 2 / 2)) ^ 2 := by
        rcases hx with hx | hx
        · have : 3 / 2 * p ^ 2 < h + p ^ 2 / 2 / 2 - x := by nlinarith
          nlinarith
        · have : 3 / 2 * p ^ 2 < x - (h + p ^ 2 / 2 / 2) := by nlinarith
          nlinarith
      nlinarith
    have k := mul_lt_mul_of_pos_left far k0
    have k' : (eN μ ν : ℝ) / ((p + 2) * (p ^ 2 / 2 - p)) * (2 * ((p + 2) * (p ^ 2 / 2 - p))) = 2 * eN μ ν := by field_simp
    rw [mul_add, k'] at k
    have : (x - (h + p ^ 2 / 2 / 2)) ^ 2 = (x - h - p ^ 2 / 2 / 2) ^ 2 := by ring
    nlinarith [sq_nonneg (z - d)]
  · rw [e] at hf ⊢
    have nm := fun x z => squareB_named (h := h) (d := (d : ℝ)) hp h0 h1 h2 x z
    have a1 := hf _ c₁ (d + b2 μ ν) (nm _ _ (Or.inl ⟨Or.inl rfl, Or.inl (by push_cast; ring)⟩))
    have a2 := hf _ c₁ (d - b2 μ ν) (nm _ _ (Or.inl ⟨Or.inl rfl, Or.inr (by push_cast; ring)⟩))
    have a3 := hf _ c₂ (d + b2 μ ν) (nm _ _ (Or.inl ⟨Or.inr rfl, Or.inl (by push_cast; ring)⟩))
    have a4 := hf _ c₃ (d + b3 μ ν) (nm _ _ (Or.inr (Or.inl ⟨rfl, Or.inl (by push_cast; ring)⟩)))
    simp only [ev] at a1 a2 a3 a4
    push_cast at a1 a2 a3 a4
    have z3 : f 3 = -2 * d * f 4 := mul_left_cancel₀ b20.ne' (by linear_combination (a1 - a2) / 2)
    have x12 : p ^ 2 / 2 + 2 ≠ 0 := by positivity
    have z1 : f 1 = -(2 * h + p ^ 2 / 2) * f 2 := mul_left_cancel₀ x12 (by linear_combination a3 - a1)
    have b5' : (b3 μ ν : ℝ) ^ 2 - (b2 μ ν : ℝ) ^ 2 = eN μ ν := by exact_mod_cast b5
    have z4 : f 4 * eN μ ν = f 2 * ((p + 2) * (p ^ 2 / 2 - p)) := by
      rw [z3, z1] at a1 a4; rw [← b5']; linear_combination a4 - a1
    have z4' : f 2 = f 4 * (eN μ ν / ((p + 2) * (p ^ 2 / 2 - p))) := by rw [← mul_div_assoc, eq_div_iff Δ0.ne', z4]
    refine ⟨f 4, fun y s => ?_⟩
    rw [squareB_F]
    have z0 : f 0 = -(f 1 * (h - 1) + f 2 * (h - 1) ^ 2 + f 3 * (d + b2 μ ν) + f 4 * (d + b2 μ ν) ^ 2) := by linear_combination a1
    simp only [ev]
    rw [z0, z3, z1]
    linear_combination ((y - h - p ^ 2 / 2 / 2) ^ 2 - (p ^ 2 / 2 / 2 + 1) ^ 2) * z4'

end PT4.LocSys
