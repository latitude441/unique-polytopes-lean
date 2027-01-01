/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalSystems.Caps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Caps whose rim has only the named cells

HAND PROOF. (a) A cell (x, d+k) of the chord cap is in the rim if and only if k^2 = (1+θ)B^2 - θ with θ = ((x₄-c)^2 - (x-c)^2)/δ. For irrational θ this is impossible (B ≥ 2). For θ = 0 and θ = -1 the cell is named. Let θ be rational, not 0 and not -1, and let ℓ ≥ 5
be a prime that divides no numerator or denominator of θ and 1+θ. If (1+θ)B^2 - θ were a square for all residues B modulo ℓ, then s ↦ (1+θ)s - θ would be an injective map of the set S of the squares into itself, so a permutation of S. The sum of the elements of S is 0,
because S is invariant under the factor 4 and 3 ≠ 0. So θ·|S| = 0 modulo ℓ, although 0 < |S| < ℓ. So there is a residue class for B modulo ℓ without a further rim cell. Different primes for the different θ and the Chinese remainder theorem give one B for all columns.
(b) Here k^2 = b₂^2 - eθ with θ = ((x-h-r/2)^2 - (r/2+1)^2)/Δ. Let θ = a/b be rational, not 0, 1, -1. For ν = 1 we have b^2 (b (b₂^2 - eθ))... = P^2 + Lμ + R with a polynomial P of degree 2 in μ and L = 8ab(b^2-a^2) ≠ 0; so for all large integers μ the number is positive and lies
strictly between two neighbouring squares, and it is no square. Take one large μ₀ for all columns. If an integer n > 0 is no square, then no integer m ≡ n modulo n^2 is a square: m = n(1 + nt), and the factors are coprime. So no pair (μ, ν) that is congruent to (μ₀, 1) modulo the product
of these n^2 gives a further rim cell, and there are such pairs with ν > 0 and 2ν < μ < 3ν.

FIDELITY. The finite set S contains the columns, the rows are all integers, the centre d is any integer. The conclusion says that each rim cell is one of the eight named cells. In (b) the hypothesis is the printed one: each of the numbers h+r-p-1 and h+r+p-1 is not in S or is one of the four named columns.
The proof of (b) does not use the bound of Hasse, so no published theorem is a hypothesis here. -/

namespace PT4.LocSys

open PT4.Arith (Ell)

/-! ## 1. Residues modulo a prime -/

theorem zmod_small {ℓ : ℕ} {k : ℕ} (h0 : 0 < k) (h : k < ℓ) : ((k : ℕ) : ZMod ℓ) ≠ 0 := fun e =>
  absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff _ _).1 e)) (by omega)

/-- a nonsingular conic: some value A B^2 + b is not a square -/
theorem conic {ℓ : ℕ} [Fact ℓ.Prime] (h5 : 5 ≤ ℓ) {A b : ZMod ℓ} (hA : A ≠ 0) (hb : b ≠ 0) : ∃ B : ZMod ℓ, ∀ k : ZMod ℓ, k ^ 2 ≠ A * B ^ 2 + b := by
  classical
  by_contra hc
  push Not at hc
  let S : Finset (ZMod ℓ) := Finset.univ.image fun x => x ^ 2
  have mS : ∀ s, s ∈ S ↔ ∃ x, x ^ 2 = s := fun s => by simp [S]
  have perm : ∀ f : ZMod ℓ → ZMod ℓ, Function.Injective f → (∀ s ∈ S, f s ∈ S) → S.sum f = S.sum id := fun f hf h => by
    have e : S.image f = S := Finset.eq_of_subset_of_card_le (fun y hy => by obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy; exact h s hs) (Finset.card_image_of_injective S hf).ge
    conv_rhs => rw [← e]
    exact (Finset.sum_image (f := id) (g := f) (s := S) fun _ _ _ _ q => hf q).symm
  have h3 : (3 : ZMod ℓ) ≠ 0 := by simpa using zmod_small (ℓ := ℓ) (k := 3) (by omega) (by omega)
  have h4 : (4 : ZMod ℓ) ≠ 0 := by simpa using zmod_small (ℓ := ℓ) (k := 4) (by omega) (by omega)
  have e4 := perm (fun s => 4 * s) (fun x y q => mul_left_cancel₀ h4 q) fun s hs => by
    obtain ⟨x, rfl⟩ := (mS s).1 hs; exact (mS _).2 ⟨2 * x, by ring⟩
  have e4' : 4 * S.sum id = S.sum id := by have h := e4; rw [← Finset.mul_sum] at h; exact h
  have s0 : S.sum id = 0 := (mul_eq_zero.1 (by linear_combination e4' : (3 : ZMod ℓ) * S.sum id = 0)).resolve_left h3
  have e1 := perm (fun s => A * s + b) (fun x y q => mul_left_cancel₀ hA (add_right_cancel q)) fun s hs => by
    obtain ⟨x, rfl⟩ := (mS s).1 hs; obtain ⟨k, hk⟩ := hc x; exact (mS _).2 ⟨k, hk⟩
  have e1' : A * S.sum id + S.card * b = S.sum id := by have h := e1; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h; exact h
  rw [s0, mul_zero, zero_add] at e1'
  have c0 := (mul_eq_zero.1 e1').resolve_right hb
  have d := (ZMod.natCast_eq_zero_iff _ _).1 c0
  have pos : 0 < S.card := Finset.card_pos.2 ⟨0, (mS 0).2 ⟨0, by ring⟩⟩
  have le := Nat.le_of_dvd pos d
  have un : S = Finset.univ := Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by rw [ZMod.card]; exact le))
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod ℓ) (by rw [ZMod.ringChar_zmod_n]; omega)
  obtain ⟨x, hx⟩ := (mS a).1 (un ▸ Finset.mem_univ a)
  exact ha ⟨x, by rw [← hx, pow_two]⟩

/-- P holds on a residue class modulo arbitrarily large primes -/
def ModP (P : ℤ → Prop) : Prop := ∀ N : ℕ, ∃ ℓ : ℕ, ℓ.Prime ∧ N < ℓ ∧ ∃ r : ℤ, ∀ B, B ≡ r [ZMOD ℓ] → P B

/-- the Chinese remainder theorem for finitely many such conditions -/
theorem crt {α : Type} [DecidableEq α] (T : Finset α) (P : α → ℤ → Prop) (h : ∀ a ∈ T, ModP (P a)) :
    ∃ M : ℕ, 0 < M ∧ ∃ r : ℤ, ∀ B, B ≡ r [ZMOD M] → ∀ a ∈ T, P a B := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 0, fun _ _ a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert a T _ ih =>
    obtain ⟨M, hM, r, hr⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    obtain ⟨ℓ, hℓ, hl, s, hs⟩ := h a (Finset.mem_insert_self a T) M
    have cop : IsCoprime (M : ℤ) (ℓ : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hℓ).2 fun d => absurd (Nat.le_of_dvd hM d) (by omega)).symm
    obtain ⟨u, v, e⟩ := cop
    refine ⟨M * ℓ, Nat.mul_pos hM hℓ.pos, r * (v * ℓ) + s * (u * M), fun B hB b hb => ?_⟩
    have h1 : B ≡ r * (v * ℓ) + s * (u * M) [ZMOD M] := Int.modEq_iff_dvd.2 ((Dvd.intro (ℓ : ℤ) (by push_cast; rfl)).trans (Int.modEq_iff_dvd.1 hB))
    have h2 : B ≡ r * (v * ℓ) + s * (u * M) [ZMOD ℓ] := Int.modEq_iff_dvd.2 ((Dvd.intro_left (M : ℤ) (by push_cast; rfl)).trans (Int.modEq_iff_dvd.1 hB))
    rcases Finset.mem_insert.1 hb with rfl | hb
    · refine hs B (h2.trans ?_)
      exact (Int.modEq_iff_dvd.2 ⟨(s - r) * v, by linear_combination (-s) * e⟩)
    · refine hr B (h1.trans ?_) b hb
      exact (Int.modEq_iff_dvd.2 ⟨(r - s) * u, by linear_combination (-r) * e⟩)

/-- one rational number θ, not 0 and not -1 -/
theorem conic_mod (θ : ℚ) (h0 : θ ≠ 0) (h1 : θ ≠ -1) : ModP fun B => ∀ k : ℤ, (k : ℚ) ^ 2 ≠ (1 + θ) * (B : ℚ) ^ 2 - θ := by
  intro N
  obtain ⟨a, ha'⟩ : ∃ a : ℤ, a = θ.num := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n : ℤ, n = (θ.den : ℤ) := ⟨_, rfl⟩
  have hn : 0 < n := by rw [hn']; exact_mod_cast θ.den_pos
  have hθ : θ = (a : ℚ) / n := by rw [ha', hn']; exact_mod_cast (Rat.num_div_den θ).symm
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha : a ≠ 0 := by rw [ha']; exact Rat.num_ne_zero.2 h0
  have han : a + n ≠ 0 := fun e => h1 (by rw [hθ, div_eq_iff hn']; have : (a : ℚ) + n = 0 := by exact_mod_cast e
                                          linear_combination this)
  obtain ⟨ℓ, hl, hp⟩ := Nat.exists_infinite_primes (N + 6 + a.natAbs + n.natAbs + (a + n).natAbs)
  have : Fact ℓ.Prime := ⟨hp⟩
  have nz : ∀ z : ℤ, z ≠ 0 → z.natAbs < ℓ → (z : ZMod ℓ) ≠ 0 := fun z hz hb e => by
    have := Int.natAbs_dvd_natAbs.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd z ℓ).1 e)
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) this) (by simpa using hb)
  have na := nz a ha (by omega)
  have nn := nz n hn.ne' (by omega)
  have nan := nz (a + n) han (by omega)
  obtain ⟨B0, hB0⟩ := conic (ℓ := ℓ) (by omega) (A := ((a + n : ℤ) : ZMod ℓ) / n) (b := -(a : ZMod ℓ) / n) (div_ne_zero nan nn) (div_ne_zero (neg_ne_zero.2 na) nn)
  refine ⟨ℓ, hp, by omega, (B0.val : ℤ), fun B hB k hk => hB0 (k : ZMod ℓ) ?_⟩
  have eB : (B : ZMod ℓ) = B0 := by rw [(ZMod.intCast_eq_intCast_iff B _ ℓ).2 hB]; simp
  have hz : n * k ^ 2 = (a + n) * B ^ 2 - a := by
    have : (n : ℚ) * (k : ℚ) ^ 2 = (a + n) * (B : ℚ) ^ 2 - a := by rw [hk, hθ]; field_simp; ring
    exact_mod_cast this
  have hz' := congrArg (fun z : ℤ => (z : ZMod ℓ)) hz
  push_cast at hz'
  rw [eB] at hz'
  push_cast
  field_simp
  linear_combination hz'

/-! ## 2. The chord cap -/

/-- LEMMA (a). For each choice of the four columns there is a number B for which the rim of the chord cap has only the eight named cells.
Printed words: "Let a finite set of columns be given. (a) For each choice of x_1, .., x_4 there is a number B for which the rim of (the chord cap) has only the eight named cells."
HAND PROOF. See the heading. FIDELITY. See the heading; B ≥ 2 as in the text before the lemma, and B does not depend on the centre d. -/
theorem chordB_rim (S : Finset ℝ) {x₁ x₂ x₃ x₄ : ℝ} (h13 : x₁ < x₃) (h34 : x₃ < x₄) (hs : x₁ + x₂ = x₃ + x₄) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ d : ℤ, ∀ x ∈ S, ∀ z : ℤ, (chordB x₁ x₂ x₄ d B).F x z = 0 →
      ((x = x₁ ∨ x = x₂) ∧ ((z : ℝ) = d + 1 ∨ (z : ℝ) = d - 1)) ∨ ((x = x₃ ∨ x = x₄) ∧ ((z : ℝ) = d + B ∨ (z : ℝ) = d - B)) := by
  classical
  have δ0 := chord_pos h13 h34 hs
  set c := (x₁ + x₂) / 2 with hc
  set δ := (x₂ - c) ^ 2 - (x₄ - c) ^ 2 with hδ
  let θ : ℝ → ℝ := fun x => ((x₄ - c) ^ 2 - (x - c) ^ 2) / δ
  let T : Finset ℚ := ((S.image θ).preimage (fun q : ℚ => (q : ℝ)) Rat.cast_injective.injOn).filter fun q => q ≠ 0 ∧ q ≠ -1
  obtain ⟨M, hM, r, hr⟩ := crt T (fun θ B => ∀ k : ℤ, (k : ℚ) ^ 2 ≠ (1 + θ) * (B : ℚ) ^ 2 - θ) fun q hq => conic_mod q (Finset.mem_filter.1 hq).2.1 (Finset.mem_filter.1 hq).2.2
  obtain ⟨B, hB2, hBr⟩ : ∃ B : ℕ, 2 ≤ B ∧ (B : ℤ) ≡ r [ZMOD M] := by
    refine ⟨(r + M * (|r| + 2)).toNat, ?_, ?_⟩
    all_goals have k : 2 ≤ r + M * (|r| + 2) := by nlinarith [neg_abs_le r, abs_nonneg r, (by exact_mod_cast hM : (1 : ℤ) ≤ M)]
    · omega
    · rw [Int.toNat_of_nonneg (by linarith)]; exact Int.modEq_iff_dvd.2 ⟨-(|r| + 2), by ring⟩
  refine ⟨B, hB2, fun d x hx z hz => ?_⟩
  have hB : (2 : ℝ) ≤ B := by exact_mod_cast hB2
  have hB1 : (0 : ℝ) < (B : ℝ) ^ 2 - 1 := by nlinarith
  have key : (((z - d : ℤ) : ℝ)) ^ 2 = (1 + θ x) * (B : ℝ) ^ 2 - θ x := by
    rw [chordB_F, ← hc, ← hδ] at hz
    have e1 : δ * θ x = (x₄ - c) ^ 2 - (x - c) ^ 2 := by simp only [θ]; field_simp
    have h2 : δ * (((z : ℝ) - d) ^ 2 - (B : ℝ) ^ 2) = (B ^ 2 - 1) * (δ * θ x) := by
      rw [e1]; field_simp at hz; linear_combination hz
    have h3 := mul_left_cancel₀ δ0.ne' (by linear_combination h2 : δ * (((z : ℝ) - d) ^ 2 - (B : ℝ) ^ 2) = δ * ((B ^ 2 - 1) * θ x))
    push_cast; linear_combination h3
  have th : ∀ y : ℝ, θ x = y → (x - c) ^ 2 = (x₄ - c) ^ 2 - δ * y := fun y hy => by
    rw [← hy]; simp only [θ]; field_simp; ring
  -- θ is rational
  obtain ⟨q, hq⟩ : ∃ q : ℚ, (q : ℝ) = θ x := ⟨(((z - d : ℤ) : ℚ) ^ 2 - (B : ℚ) ^ 2) / ((B : ℚ) ^ 2 - 1), by
    rw [show θ x = ((((z - d : ℤ) : ℝ)) ^ 2 - (B : ℝ) ^ 2) / ((B : ℝ) ^ 2 - 1) by rw [key]; field_simp; ring]; push_cast; rfl⟩
  have sqz : ∀ y : ℝ, (((z - d : ℤ) : ℝ)) ^ 2 = y ^ 2 → (z : ℝ) = d + y ∨ (z : ℝ) = d - y := fun y h => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with e | e <;> push_cast at e
    · left; linarith
    · right; linarith
  by_cases q0 : q = 0
  · have t0 : θ x = 0 := by rw [← hq, q0]; norm_num
    right
    refine ⟨?_, sqz B (by rw [key, t0]; ring)⟩
    have := th 0 t0
    have h' : (x - x₄) * (x - x₃) = 0 := by rw [hc] at this; linear_combination this + (x - x₄) * hs
    rcases mul_eq_zero.1 h' with e | e
    · right; linarith
    · left; linarith
  by_cases q1 : q = -1
  · have t0 : θ x = -1 := by rw [← hq, q1]; norm_num
    left
    refine ⟨?_, sqz 1 (by rw [key, t0]; ring)⟩
    have := th (-1) t0
    have h' : (x - x₁) * (x - x₂) = 0 := by rw [hδ, hc] at this; linear_combination this
    rcases mul_eq_zero.1 h' with e | e
    · left; linarith
    · right; linarith
  · refine absurd ?_ (hr B hBr q (Finset.mem_filter.2 ⟨Finset.mem_preimage.2 (Finset.mem_image.2 ⟨x, hx, hq.symm⟩), q0, q1⟩) (z - d))
    rw [← hq] at key
    exact_mod_cast key

/-! ## 3. The square cap -/

/-- an integer congruent to n modulo n^2 is no square if n > 0 is no square -/
theorem no_sq {n m : ℤ} (hn : 0 < n) (h : ∀ k : ℤ, k ^ 2 ≠ n) (e : m ≡ n [ZMOD n ^ 2]) (k : ℤ) : k ^ 2 ≠ m := by
  intro hk
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 e.symm
  have e1 : n * (1 + n * t) = k ^ 2 := by rw [hk]; linear_combination -ht
  have g : Int.gcd n (1 + n * t) = 1 := Int.isCoprime_iff_gcd_eq_one.1 ⟨-t, 1, by ring⟩
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one g e1
  · exact h a ha.symm
  · nlinarith [sq_nonneg a]

/-- b^2 (b₂^2 - e θ) for θ = a/b -/
def gN (a b μ ν : ℤ) : ℤ := b ^ 2 * (μ ^ 2 + ν ^ 2) ^ 2 - 4 * a * b * (μ * ν * (μ ^ 2 - ν ^ 2))

/-- for all large μ the number is positive and no square -/
theorem quartic {a b : ℤ} (hb : 0 < b) (h0 : a ≠ 0) (h1 : a ≠ b) (h2 : a ≠ -b) : ∃ T : ℤ, ∀ μ, T ≤ μ → 0 < gN a b μ 1 ∧ ∀ k : ℤ, k ^ 2 ≠ gN a b μ 1 := by
  set L := 8 * a * b * (b ^ 2 - a ^ 2) with hL
  set R := b ^ 4 - (b ^ 2 - 2 * a ^ 2) ^ 2 with hR
  have L0 : L ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h0) hb.ne') fun e => by
    have : (b - a) * (b + a) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with q | q
    · exact h1 (by linarith)
    · exact h2 (by linarith)
  refine ⟨4 * |a * b| + |L| + 4 * a ^ 2 + |R| + 2, fun μ hμ => ?_⟩
  have L1 : 1 ≤ |L| := Int.one_le_abs L0
  have n1 := abs_nonneg (a * b); have n2 := abs_nonneg R; have n3 := sq_nonneg a
  have hb2 : 1 ≤ b ^ 2 := by nlinarith
  have μ0 : 2 ≤ μ := by linarith
  set P := b ^ 2 * μ ^ 2 - 2 * (a * b) * μ + (b ^ 2 - 2 * a ^ 2) with hP
  set E := L * μ + R with hE
  have id : b ^ 2 * gN a b μ 1 = P ^ 2 + E := by simp only [gN, hP, hE, hL, hR]; ring
  have u1 : a * b * μ ≤ |a * b| * μ := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have u2 : |E| ≤ |L| * μ + |R| := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ μ)]
  have big : (4 * |a * b| + |L| + 4 * a ^ 2 + |R| + 2) * μ ≤ μ * μ := mul_le_mul_of_nonneg_right hμ (by linarith)
  have s1 : (4 * a ^ 2 + |R| + 2) * 1 ≤ (4 * a ^ 2 + |R| + 2) * μ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have s2 : 1 * μ ^ 2 ≤ b ^ 2 * μ ^ 2 := mul_le_mul_of_nonneg_right hb2 (sq_nonneg μ)
  have small : |E| < 2 * P - 1 := by rw [hP]; linarith [sq_nonneg μ]
  have E0 : E ≠ 0 := by
    intro e
    have : |L| * μ = |R| := by rw [← abs_of_nonneg (by linarith : 0 ≤ μ), ← abs_mul, ← abs_neg R]; congr 1; linarith
    nlinarith [mul_le_mul_of_nonneg_right L1 (by linarith : (0 : ℤ) ≤ μ), abs_nonneg L]
  have P1 : 1 ≤ P := by linarith [abs_nonneg E]
  obtain ⟨l1, l2⟩ := abs_lt.1 small
  refine ⟨?_, fun k hk => ?_⟩
  · by_contra q
    have : b ^ 2 * gN a b μ 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) (not_lt.1 q)
    nlinarith [sq_nonneg (P - 1)]
  · have hy : (|b * k|) ^ 2 = P ^ 2 + E := by rw [sq_abs, ← id, ← hk]; ring
    have y0 := abs_nonneg (b * k)
    rcases lt_or_gt_of_ne E0 with n | n
    · have q1 : |b * k| < P := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by rw [hy]; linarith)
      have q2 : (|b * k|) ^ 2 ≤ (P - 1) ^ 2 := pow_le_pow_left₀ y0 (by linarith) 2
      have q3 : (P - 1) ^ 2 = P ^ 2 - 2 * P + 1 := by ring
      linarith
    · have q1 : P < |b * k| := lt_of_pow_lt_pow_left₀ 2 y0 (by rw [hy]; linarith)
      have q2 : (P + 1) ^ 2 ≤ (|b * k|) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have q3 : (P + 1) ^ 2 = P ^ 2 + 2 * P + 1 := by ring
      linarith

/-- LEMMA (b). There are μ, ν for which the rim of the translate by h of the square cap has only the eight named cells.
Printed words: "Suppose that each of the two numbers h+r-p-1 and h+r+p-1 is not a column or is one of the four named columns. Then there are μ, ν for which the rim of the translate of (the square cap) by h has only the eight named cells."
HAND PROOF. See the heading. FIDELITY. See the heading; here r = p^2/2, p > 2, ν > 0 and 2ν < μ < 3ν as in the text before the lemma. The four named columns are h-1, h+r+1, h+p+1, h+1-p. -/
theorem squareB_rim (S : Finset ℝ) {p h : ℝ} (hp : 2 < p)
    (c1 : h + p ^ 2 / 2 - p - 1 ∈ S → h + p ^ 2 / 2 - p - 1 ∈ ({h - 1, h + p ^ 2 / 2 + 1, h + p + 1, h + 1 - p} : Set ℝ))
    (c2 : h + p ^ 2 / 2 + p - 1 ∈ S → h + p ^ 2 / 2 + p - 1 ∈ ({h - 1, h + p ^ 2 / 2 + 1, h + p + 1, h + 1 - p} : Set ℝ)) :
    ∃ μ ν : ℤ, 0 < ν ∧ 2 * ν < μ ∧ μ < 3 * ν ∧ ∀ d : ℤ, ∀ x ∈ S, ∀ z : ℤ, (squareB p h d μ ν).F x z = 0 →
      ((x = h - 1 ∨ x = h + p ^ 2 / 2 + 1) ∧ ((z : ℝ) = d + b2 μ ν ∨ (z : ℝ) = d - b2 μ ν)) ∨ (x = h + p + 1 ∧ ((z : ℝ) = d + b3 μ ν ∨ (z : ℝ) = d - b3 μ ν)) ∨
        (x = h + 1 - p ∧ ((z : ℝ) = d + b1 μ ν ∨ (z : ℝ) = d - b1 μ ν)) := by
  classical
  have Δ0 := delta_pos hp
  set Δ := (p + 2) * (p ^ 2 / 2 - p) with hΔ
  let θ : ℝ → ℝ := fun x => ((x - h - p ^ 2 / 2 / 2) ^ 2 - (p ^ 2 / 2 / 2 + 1) ^ 2) / Δ
  let T : Finset ℚ := ((S.image θ).preimage (fun q : ℚ => (q : ℝ)) Rat.cast_injective.injOn).filter fun q => q ≠ 0 ∧ q ≠ 1 ∧ q ≠ -1
  -- one large μ₀ for all θ
  have ev : ∀ᶠ μ : ℤ in Filter.atTop, ∀ q ∈ T, 0 < gN q.num q.den μ 1 ∧ ∀ k : ℤ, k ^ 2 ≠ gN q.num q.den μ 1 := by
    rw [Filter.eventually_all_finset]
    intro q hq
    obtain ⟨-, q0, q1, q2⟩ := Finset.mem_filter.1 hq
    have den : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
    have qe : (q.num : ℚ) / ((q.den : ℤ) : ℚ) = q := by exact_mod_cast Rat.num_div_den q
    have dn : ((q.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast den.ne'
    obtain ⟨T0, hT⟩ := quartic den (Rat.num_ne_zero.2 q0) (fun e => q1 (by rw [← qe, e, div_self dn])) (fun e => q2 (by rw [← qe, e]; push_cast; rw [neg_div, div_self (by exact_mod_cast dn)]))
    exact Filter.eventually_atTop.2 ⟨T0, hT⟩
  obtain ⟨μ0, hμ1, hμ⟩ := ((Filter.eventually_ge_atTop (1 : ℤ)).and ev).exists
  set M : ℤ := ∏ q ∈ T, gN q.num q.den μ0 1 ^ 2 with hM
  have M0 : 0 < M := Finset.prod_pos fun q hq => pow_pos (hμ q hq).1 2
  set t := μ0 + 2 with ht
  set μ := μ0 + M * (2 * t + 2) with hμd
  set ν := 1 + M * t with hνd
  have Mt : t ≤ M * t := by nlinarith
  have Mμ : μ0 ≤ M * μ0 := by nlinarith
  have hν : 0 < ν := by nlinarith
  have hμν : 2 * ν < μ := by rw [hμd, hνd]; nlinarith
  have hμν' : μ < 3 * ν := by rw [hμd, hνd, ht]; nlinarith
  obtain ⟨-, -, -, e1, e2, e0⟩ := b_facts hν hμν hμν'
  have e0' : (0 : ℝ) < eN μ ν := by exact_mod_cast e0
  refine ⟨μ, ν, hν, hμν, hμν', fun d x hx z hz => ?_⟩
  have key : (((z - d : ℤ) : ℝ)) ^ 2 = (b2 μ ν : ℝ) ^ 2 - eN μ ν * θ x := by
    rw [squareB_F, ← hΔ] at hz
    have : (eN μ ν : ℝ) / Δ * ((x - h - p ^ 2 / 2 / 2) ^ 2 - (p ^ 2 / 2 / 2 + 1) ^ 2) = eN μ ν * θ x := by simp only [θ]; ring
    rw [this] at hz; push_cast; linear_combination hz
  obtain ⟨q, hq⟩ : ∃ q : ℚ, (q : ℝ) = θ x := ⟨((b2 μ ν : ℚ) ^ 2 - ((z - d : ℤ) : ℚ) ^ 2) / (eN μ ν : ℚ), by
    rw [show θ x = ((b2 μ ν : ℝ) ^ 2 - (((z - d : ℤ) : ℝ)) ^ 2) / (eN μ ν : ℝ) by rw [key]; field_simp; ring]; push_cast; rfl⟩
  have th : ∀ y : ℝ, θ x = y → (x - h - p ^ 2 / 2 / 2) ^ 2 - (p ^ 2 / 2 / 2 + 1) ^ 2 = Δ * y := fun y hy => by
    rw [← hy]; simp only [θ]; field_simp
  have sqz : ∀ y : ℤ, (((z - d : ℤ) : ℝ)) ^ 2 = (y : ℝ) ^ 2 → (z : ℝ) = d + y ∨ (z : ℝ) = d - y := fun y h => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with e | e <;> push_cast at e
    · left; linarith
    · right; linarith
  have e1' : (b2 μ ν : ℝ) ^ 2 - (b1 μ ν : ℝ) ^ 2 = eN μ ν := by exact_mod_cast e1
  have e2' : (b3 μ ν : ℝ) ^ 2 - (b2 μ ν : ℝ) ^ 2 = eN μ ν := by exact_mod_cast e2
  by_cases q0 : q = 0
  · have t0 : θ x = 0 := by rw [← hq, q0]; norm_num
    refine Or.inl ⟨?_, sqz _ (by rw [key, t0]; ring)⟩
    have h' : (x - (h - 1)) * (x - (h + p ^ 2 / 2 + 1)) = 0 := by linear_combination th 0 t0
    rcases mul_eq_zero.1 h' with e | e
    · left; linarith
    · right; linarith
  by_cases q1 : q = 1
  · have t0 : θ x = 1 := by rw [← hq, q1]; norm_num
    refine Or.inr (Or.inr ⟨?_, sqz _ (by rw [key, t0]; linear_combination e1')⟩)
    have h' : (x - (h + 1 - p)) * (x - (h + p ^ 2 / 2 + p - 1)) = 0 := by linear_combination th 1 t0 + hΔ
    rcases mul_eq_zero.1 h' with e | e
    · linarith
    · have ex : x = h + p ^ 2 / 2 + p - 1 := by linarith
      have := c2 (ex ▸ hx)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with g | g | g | g <;> exfalso <;> nlinarith
  by_cases q2 : q = -1
  · have t0 : θ x = -1 := by rw [← hq, q2]; norm_num
    refine Or.inr (Or.inl ⟨?_, sqz _ (by rw [key, t0]; linear_combination -e2')⟩)
    have h' : (x - (h + p + 1)) * (x - (h + p ^ 2 / 2 - p - 1)) = 0 := by linear_combination th (-1) t0 - hΔ
    rcases mul_eq_zero.1 h' with e | e
    · linarith
    · have ex : x = h + p ^ 2 / 2 - p - 1 := by linarith
      have := c1 (ex ▸ hx)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with g | g | g | g
      · exfalso; nlinarith
      · exfalso; nlinarith
      · linarith
      · exfalso; nlinarith
  · exfalso
    have qT : q ∈ T := Finset.mem_filter.2 ⟨Finset.mem_preimage.2 (Finset.mem_image.2 ⟨x, hx, hq.symm⟩), q0, q1, q2⟩
    obtain ⟨g0, g1⟩ := hμ q qT
    have dv : gN q.num q.den μ0 1 ^ 2 ∣ M := Finset.dvd_prod_of_mem (fun q : ℚ => gN q.num q.den μ0 1 ^ 2) qT
    have cμ : μ ≡ μ0 [ZMOD gN q.num q.den μ0 1 ^ 2] := (Int.modEq_iff_dvd.2 ((dv.mul_right (-(2 * t + 2))).trans (dvd_of_eq (by rw [hμd]; ring))))
    have cν : ν ≡ 1 [ZMOD gN q.num q.den μ0 1 ^ 2] := (Int.modEq_iff_dvd.2 ((dv.mul_right (-t)).trans (dvd_of_eq (by rw [hνd]; ring))))
    have cg : gN q.num q.den μ ν ≡ gN q.num q.den μ0 1 [ZMOD gN q.num q.den μ0 1 ^ 2] := by
      unfold gN
      exact ((((cμ.pow 2).add (cν.pow 2)).pow 2).mul_left _).sub (((cμ.mul cν).mul ((cμ.pow 2).sub (cν.pow 2))).mul_left _)
    refine no_sq g0 g1 cg (q.den * (z - d)) ?_
    have qe : (q : ℝ) = (q.num : ℝ) / ((q.den : ℤ) : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    have dn : ((q.den : ℤ) : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have : (((q.den : ℤ) : ℝ) * (((z - d : ℤ) : ℝ))) ^ 2 = (gN q.num q.den μ ν : ℝ) := by
      rw [mul_pow, key, ← hq, qe]; simp only [b2, eN, gN]; push_cast; field_simp
    exact_mod_cast this

end PT4.LocSys
