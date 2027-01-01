/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.BasicSys.Clos

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
ALL POLYNOMIALS ARE REACHED, and one finite set of names for a bounded basic set.
`K.sq`: F = 2^-h f, B = F^2, G = 8F/3 + B/2. Names of -F, kF (k <= 16), kG (k <= 6), kB (k <= 3), 2^i B (i <= h). The square rule gives G; 6G = 16F + 3B gives B; doublings give 2^h B = 2^-h f^2. All f: f g = ((f+g)^2 - f^2 - g^2)/2. For the basic set {f = 0 (f in E), f > 0 (f in H)}: the sum (1/9 + 2^-h f) + 1/9 = 2/9 gives f = 0; the name 2^-h f with its value in (0,1) gives f > 0. A coordinate i with 0 < y_i < 1 on S is itself a name: 2^k 2^-h y_i, k = 0..h, are in (0,1).

Notes on the statements. No statement of this file is an end statement.

=== STATEMENTS
* sq, ek_all, names : With d = 2^-h: if `K S h f`, |d f| < 1/1000 and |d f^2| < 1/9 on S, then `K S h (f^2)` (`K.sq`). If S is bounded, then for each polynomial f over Q `K S h f` holds for all large h (`ek_all`). For a bounded basic set S and a set T of coordinates with values in (0,1) on S there are h and one finite set M of names with `D S h M`, with the names j/9 + d X_i for all i and the names X_i for i in T, such that y(v) is in S for each v that respects M (`names`).
* raw : a raw name p, when the names j/9 + p are there
-/

/-! # Basic sys: all

An extract: this file holds only the declarations that the theorems of this repository use. -/

open MvPolynomial Filter

namespace PT4.Ari

variable {s : Type*}

open scoped Classical

section

variable {S : Set (s → ℝ)} {h : ℕ}

theorem dl_two (h : ℕ) : (2 : ℚ) ^ h * dl h = 1 := by unfold dl; rw [← mul_pow]; norm_num

theorem K.sq {f : MvPolynomial s ℚ} (a : K S h f) (sm : ∀ y ∈ S, |ev y (C (dl h) * f)| < 1 / 1000) (sm2 : ∀ y ∈ S, |ev y (C (dl h) * f ^ 2)| < 1 / 9) : K S h (f ^ 2) := by
  obtain ⟨M, DM, hM⟩ := a
  obtain ⟨F, hF⟩ : ∃ F, F = C (dl h) * f := ⟨_, rfl⟩
  rw [← hF] at hM sm
  obtain ⟨B, hB⟩ : ∃ B, B = F ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = C (8 / 3 : ℚ) * F + C (1 / 2 : ℚ) * B := ⟨_, rfl⟩
  have ee : C ((2 : ℚ) ^ h) * B = C (dl h) * f ^ 2 := by
    rw [hB, hF, mul_pow, ← mul_assoc, ← C_pow, ← C_mul, pow_two (dl h), ← mul_assoc, dl_two, one_mul]
  have sB : ∀ y ∈ S, 0 ≤ ev y B ∧ ev y B ≤ 1 / 1000 := fun y hy => by
    have := abs_lt.1 (sm y hy)
    rw [hB, ev_pow]; exact ⟨sq_nonneg _, by nlinarith [this.1, this.2]⟩
  set Φ : Finset (MvPolynomial s ℚ) := {-F} ∪ (Finset.range 17).image (fun k : ℕ => C (k : ℚ) * F) ∪ (Finset.range 7).image (fun k : ℕ => C (k : ℚ) * G) ∪
    (Finset.range 4).image (fun k : ℕ => C (k : ℚ) * B) ∪ (Finset.range (h + 1)).image (fun k : ℕ => C ((2 : ℚ) ^ k) * B) with hΦ
  have m1 : -F ∈ Φ := by simp [hΦ]
  have m2 : ∀ k ≤ 16, C ((k : ℕ) : ℚ) * F ∈ Φ := fun k hk => by
    simp only [hΦ, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, by omega, rfl⟩)))
  have m3 : ∀ k ≤ 6, C ((k : ℕ) : ℚ) * G ∈ Φ := fun k hk => by
    simp only [hΦ, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact Or.inl (Or.inl (Or.inr ⟨k, by omega, rfl⟩))
  have m4 : ∀ k ≤ 3, C ((k : ℕ) : ℚ) * B ∈ Φ := fun k hk => by
    simp only [hΦ, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact Or.inl (Or.inr ⟨k, by omega, rfl⟩)
  have m5 : ∀ k ≤ h, C ((2 : ℚ) ^ k) * B ∈ Φ := fun k hk => by
    simp only [hΦ, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact Or.inr ⟨k, by omega, rfl⟩
  refine ⟨M ∪ Φ.biUnion Nn, DM.ext Φ ?_ ?_, by rw [← ee]; exact sub_ext (m5 h le_rfl)⟩
  · intro x hx y hy
    have u := abs_lt.1 (sm y hy)
    have w := sB y hy
    simp only [hΦ, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton] at hx
    rcases hx with (((rfl | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
    · rw [ev_neg, abs_neg]; exact (sm y hy).trans (by norm_num)
    · have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have k1 : (k : ℝ) ≤ 16 := by exact_mod_cast Nat.lt_succ_iff.1 hk
      rw [ev_mul, ev_C, abs_lt]; push_cast; constructor <;> nlinarith [u.1, u.2]
    · have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have k1 : (k : ℝ) ≤ 6 := by exact_mod_cast Nat.lt_succ_iff.1 hk
      have g : |ev y G| < 1 / 200 := by rw [hG, ev_add, ev_mul, ev_mul, ev_C, ev_C, abs_lt]; push_cast; constructor <;> linarith [u.1, u.2, w.1, w.2]
      have g := abs_lt.1 g
      rw [ev_mul, ev_C, abs_lt]; push_cast; constructor <;> nlinarith [g.1, g.2]
    · have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have k1 : (k : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 hk
      rw [ev_mul, ev_C, abs_lt]; push_cast; constructor <;> nlinarith [w.1, w.2]
    · have t := sm2 y hy
      rw [← ee, ev_mul, ev_C, abs_lt] at t; push_cast at t
      have k1 : (2 : ℝ) ^ k ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 hk)
      have k0 : (0 : ℝ) < 2 ^ k := by positivity
      rw [ev_mul, ev_C, abs_lt]; push_cast
      exact ⟨by nlinarith [mul_nonneg k0.le w.1], (mul_le_mul_of_nonneg_right k1 w.1).trans_lt t.2⟩
  · intro v R
    have R0 := R.mono (Finset.subset_union_left (s₁ := M))
    have z := DM.z.trans (Finset.subset_union_left (s₂ := Φ.biUnion Nn))
    have qF := DM.q R0 hM
    have F1 := R.al_nat z (F := F) (n := 16) (fun k hk => sub_ext (m2 k hk)) (by norm_num)
    have G1 := R.al_nat z (F := G) (n := 6) (fun k hk => sub_ext (m3 k hk)) (by norm_num)
    have B1 := R.al_nat z (F := B) (n := 3) (fun k hk => sub_ext (m4 k hk)) (by norm_num)
    have B2 := R.al_two z (F := B) (n := h) (fun k hk => sub_ext (m5 k hk))
    have nG : Nn G ⊆ M ∪ Φ.biUnion Nn := by have := m3 1 (by norm_num); rw [Nat.cast_one, C_1, one_mul] at this; exact sub_ext this
    have e1 := R.al_sq z (hM.trans Finset.subset_union_left) (sub_ext m1) nG (fun y hy => ⟨sm y hy, by
      rw [hG, hB, ev_add, ev_mul, ev_mul, ev_C, ev_C, ev_pow]; push_cast; ring⟩)
    have e2 := R.al_add z (sub_ext (m2 16 le_rfl)) (sub_ext (m4 3 le_rfl)) (sub_ext (m3 6 le_rfl)) (fun y _ => by
      rw [hG]; simp only [ev_add, ev_mul, ev_C]; push_cast; ring)
    rw [F1 16 le_rfl, G1 6 le_rfl, B1 3 le_rfl, e1] at e2
    unfold Q at qF
    have qB : al v B = ev (yv h v) B := by
      have b : al v B = al v F ^ 2 := by push_cast at e2; linarith
      rw [b, qF, hB, ev_pow]
    have qG : al v G = ev (yv h v) G := by rw [e1, hG, ev_add, ev_mul, ev_mul, ev_C, ev_C, hB, ev_pow, ← qF]; push_cast; ring
    intro x hx
    simp only [hΦ, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton] at hx
    unfold Q
    rcases hx with (((rfl | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
    · have := R.al_add z (hM.trans Finset.subset_union_left) (sub_ext m1) z (fun y _ => by simp)
      rw [R.al_zero z] at this; rw [ev_neg]; linarith
    · rw [F1 k (by omega), ev_mul, ev_C, qF]; push_cast; rfl
    · rw [G1 k (by omega), ev_mul, ev_C, qG]; push_cast; rfl
    · rw [B1 k (by omega), ev_mul, ev_C, qB]; push_cast; rfl
    · rw [B2 k (by omega), ev_mul, ev_C, qB]; push_cast; rfl

theorem K.zero (S : Set (s → ℝ)) (h : ℕ) : K S h 0 := ⟨Nn 0, D.zero S h, by rw [mul_zero]⟩

/-- a raw name p, when the names j/9 + p are there -/
theorem D.raw {M : Finset (MvPolynomial s ℚ)} (a : D S h M) {p : MvPolynomial s ℚ} (hp : Nn p ⊆ M) (rg : ∀ y ∈ S, 0 < ev y p ∧ ev y p < 1) : D S h (M ∪ {p}) := by
  refine ⟨fun x hx => ?_, a.z.trans Finset.subset_union_left, fun v R x hx => ?_⟩
  · rcases Finset.mem_union.1 hx with k | k
    · exact a.rg x k
    · rw [Finset.mem_singleton.1 k]; exact rg
  · have R0 := R.mono (Finset.subset_union_left (s₁ := M))
    rcases Finset.mem_union.1 hx with k | k
    · exact a.fo v R0 x k
    · obtain rfl := Finset.mem_singleton.1 k
      have b := R.ln _ hx _ (Finset.mem_union_left _ (a.z (nm_mem le_rfl (by omega)))) _ (Finset.mem_union_left _ (hp (nm_mem le_rfl (by omega)))) 0 (by omega) (fun y _ => by
        rw [ev_nm, ev_nm, ev_zero]; push_cast; ring)
      rw [a.fo v R0 _ (a.z (nm_mem le_rfl (by omega))), a.fo v R0 _ (hp (nm_mem le_rfl (by omega))), ev_nm, ev_nm, ev_zero] at b
      push_cast at b; linarith

/-- the double of a name -/
theorem D.dbl {M : Finset (MvPolynomial s ℚ)} (a : D S h M) {p q : MvPolynomial s ℚ} (hp : p ∈ M) (e : q = C 2 * p) (rg : ∀ y ∈ S, 0 < ev y q ∧ ev y q < 1) : D S h (M ∪ {q}) := by
  refine ⟨fun x hx => ?_, a.z.trans Finset.subset_union_left, fun v R x hx => ?_⟩
  · rcases Finset.mem_union.1 hx with k | k
    · exact a.rg x k
    · rw [Finset.mem_singleton.1 k]; exact rg
  · have R0 := R.mono (Finset.subset_union_left (s₁ := M))
    rcases Finset.mem_union.1 hx with k | k
    · exact a.fo v R0 x k
    · obtain rfl := Finset.mem_singleton.1 k
      have b := R.ln _ (Finset.mem_union_left _ hp) _ (Finset.mem_union_left _ hp) _ hx 0 (by omega) (fun y _ => by rw [e, ev_mul, ev_C]; push_cast; ring)
      rw [a.fo v R0 p hp] at b
      rw [e] at b ⊢; rw [ev_mul, ev_C]; push_cast at b ⊢; linarith

theorem D.up {M : Finset (MvPolynomial s ℚ)} (a : D S h M) {p : MvPolynomial s ℚ} (hp : p ∈ M) (n : ℕ) (rg : ∀ y ∈ S, 0 < ev y (C ((2 : ℚ) ^ n) * p) ∧ ev y (C ((2 : ℚ) ^ n) * p) < 1) :
    ∃ M', D S h M' ∧ C ((2 : ℚ) ^ n) * p ∈ M' := by
  induction n with
  | zero => exact ⟨M, a, by simpa using hp⟩
  | succ n ih =>
    have e : C ((2 : ℚ) ^ (n + 1)) * p = C 2 * (C ((2 : ℚ) ^ n) * p) := by rw [← mul_assoc, ← C_mul, pow_succ, mul_comm ((2 : ℚ) ^ n)]
    obtain ⟨M', D', m⟩ := ih fun y hy => by
      have := rg y hy; rw [e, ev_mul, ev_C] at this; push_cast at this
      exact ⟨by linarith [this.1], by linarith [this.1, this.2]⟩
    exact ⟨_, D'.dbl m e rg, by simp⟩

theorem D.many {ι : Type*} (t : Finset ι) {P : ι → Finset (MvPolynomial s ℚ) → Prop} (mo : ∀ i M M', M ⊆ M' → P i M → P i M') (ex : ∀ i ∈ t, ∃ M, D S h M ∧ P i M) :
    ∃ M, D S h M ∧ ∀ i ∈ t, P i M := by
  induction t using Finset.induction_on with
  | empty => exact ⟨_, D.zero S h, by simp⟩
  | insert i t _ ih =>
    obtain ⟨M, a, b⟩ := ih fun i hi => ex i (Finset.mem_insert_of_mem hi)
    obtain ⟨M', a', b'⟩ := ex i (Finset.mem_insert_self i t)
    refine ⟨M ∪ M', a.union a', fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact mo _ _ _ Finset.subset_union_right b'
    · exact mo _ _ _ Finset.subset_union_left (b j hj)

end

section

variable {S : Set (s → ℝ)} (hS : ∀ i, Bd S (X i))

include hS

theorem ek_add {f g : MvPolynomial s ℚ} (a : ∀ᶠ h in atTop, K S h f) (b : ∀ᶠ h in atTop, K S h g) : ∀ᶠ h in atTop, K S h (f + g) := by
  filter_upwards [a, b, small (bd_all hS (f + g)) (e := 1 / 9) (by norm_num)] with h x y z using x.add y z

theorem ek_neg {f : MvPolynomial s ℚ} (a : ∀ᶠ h in atTop, K S h f) : ∀ᶠ h in atTop, K S h (-f) := by
  filter_upwards [a, small (bd_all hS f) (e := 1 / 9) (by norm_num)] with h x z using x.neg z

theorem ek_frac {f : MvPolynomial s ℚ} (a : ∀ᶠ h in atTop, K S h f) {n : ℕ} (hn : 1 ≤ n) : ∀ᶠ h in atTop, K S h (C (1 / (n : ℚ)) * f) := by
  filter_upwards [a, small (bd_all hS f) (e := 1 / 9) (by norm_num)] with h x z using x.frac hn z

theorem ek_sq {f : MvPolynomial s ℚ} (a : ∀ᶠ h in atTop, K S h f) : ∀ᶠ h in atTop, K S h (f ^ 2) := by
  filter_upwards [a, small (bd_all hS f) (e := 1 / 1000) (by norm_num), small (bd_all hS (f ^ 2)) (e := 1 / 9) (by norm_num)] with h x z w using x.sq z w

theorem ek_one : ∀ᶠ h in atTop, K S h (1 : MvPolynomial s ℚ) := by
  filter_upwards [eventually_ge_atTop 1, small (bd_all hS 1) (e := 1 / 9) (by norm_num)] with h x z using K.one x z

theorem ek_nat (n : ℕ) : ∀ᶠ h in atTop, K S h (C (n : ℚ)) := by
  induction n with
  | zero => exact Eventually.of_forall fun h => by rw [Nat.cast_zero, C_0]; exact K.zero S h
  | succ n ih => have := ek_add hS ih (ek_one hS); rwa [← C_1, ← C_add, ← Nat.cast_succ] at this

theorem ek_C (a : ℚ) : ∀ᶠ h in atTop, K S h (C a) := by
  have k : ∀ n : ℕ, ∀ᶠ h in atTop, K S h (C ((n : ℚ) / a.den)) := fun n => by
    have := ek_frac hS (ek_nat hS n) (n := a.den) a.den_pos
    rwa [← C_mul, one_div_mul_eq_div] at this
  rcases le_total 0 a.num with p | p
  · have := k a.num.toNat
    rwa [show ((a.num.toNat : ℕ) : ℚ) = (a.num : ℚ) by exact_mod_cast Int.toNat_of_nonneg p, Rat.num_div_den] at this
  · have := ek_neg hS (k (-a.num).toNat)
    rwa [show (((-a.num).toNat : ℕ) : ℚ) = -(a.num : ℚ) by exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.2 p), neg_div, Rat.num_div_den, C_neg, neg_neg] at this

theorem ek_all (f : MvPolynomial s ℚ) : ∀ᶠ h in atTop, K S h f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ek_C hS a
  | add p q hp hq => exact ek_add hS hp hq
  | mul_X p i hp =>
    have x : ∀ᶠ h in atTop, K S h (X i) := by
      filter_upwards [small (hS i) (e := 1 / 9) (by norm_num)] with h z using K.X z
    have := ek_frac hS (ek_add hS (ek_sq hS (ek_add hS hp x)) (ek_neg hS (ek_add hS (ek_sq hS hp) (ek_sq hS x)))) (n := 2) (by norm_num)
    have e : C (1 / ((2 : ℕ) : ℚ)) * ((p + X i) ^ 2 + -(p ^ 2 + X i ^ 2)) = p * X i := by
      have : (C (1 / ((2 : ℕ) : ℚ)) : MvPolynomial s ℚ) * 2 = 1 := by
        rw [show (2 : MvPolynomial s ℚ) = C 2 from (map_ofNat (C : ℚ →+* MvPolynomial s ℚ) 2).symm, ← C_mul]; norm_num
      linear_combination (p * X i) * this
    rwa [e] at this

end

/-- one finite set of names for a bounded basic set; the coordinates i in T are names themselves -/
theorem names [Finite s] {E H : Finset (MvPolynomial s ℚ)} (hS : ∀ i, Bd (Basic E H) (X i)) (T : Finset s) (hT : ∀ i ∈ T, ∀ y ∈ Basic E H, 0 < y i ∧ y i < 1) :
    ∃ h M, D (Basic E H) h M ∧ (∀ i, Nn (C (dl h) * X i) ⊆ M) ∧ (∀ i ∈ T, X i ∈ M) ∧ ∀ v, Resp (Basic E H) M v → yv h v ∈ Basic E H := by
  cases nonempty_fintype s
  have ev1 : ∀ᶠ h in atTop, (∀ i ∈ (Finset.univ : Finset s), K (Basic E H) h (X i)) ∧ (∀ f ∈ E, K (Basic E H) h f) ∧ (∀ f ∈ H, K (Basic E H) h f) ∧
      (∀ f ∈ H, ∀ y ∈ Basic E H, |ev y (C (dl h) * f)| < 1) :=
    ((Filter.eventually_all_finset _).2 fun i _ => ek_all hS _).and (((Filter.eventually_all_finset _).2 fun i _ => ek_all hS _).and
      (((Filter.eventually_all_finset _).2 fun i _ => ek_all hS _).and ((Filter.eventually_all_finset _).2 fun i _ => small (bd_all hS i) one_pos)))
  obtain ⟨h, kX, kE, kH, sH⟩ := ev1.exists
  have dp := dl_pos h
  obtain ⟨M1, D1, P1⟩ := D.many (S := Basic E H) (h := h) (Finset.univ : Finset s) (P := fun i M => Nn (C (dl h) * X i) ⊆ M) (fun i M M' k a => a.trans k) kX
  obtain ⟨M2, D2, P2⟩ := D.many (S := Basic E H) (h := h) E (P := fun f M => Nn (C (dl h) * f) ⊆ M) (fun i M M' k a => a.trans k) kE
  obtain ⟨M3, D3, P3⟩ := D.many (S := Basic E H) (h := h) H (P := fun f M => C (dl h) * f ∈ M) (fun i M M' k a => k a) fun f hf => by
    obtain ⟨M, a, b⟩ := kH f hf
    exact ⟨_, a.raw b fun y hy => ⟨by rw [ev_mul, ev_C]; exact mul_pos dp (hy.2 f hf), (abs_lt.1 (sH f hf y hy)).2⟩, by simp⟩
  obtain ⟨M4, D4, P4⟩ := D.many (S := Basic E H) (h := h) T (P := fun i M => X i ∈ M) (fun i M M' k a => k a) fun i hi => by
    obtain ⟨M, a, b⟩ := kX i (Finset.mem_univ i)
    have d1 : (dl h : ℝ) ≤ 1 := by unfold dl; push_cast; exact pow_le_one₀ (by norm_num) (by norm_num)
    have a' := a.raw b fun y hy => by
      rw [ev_mul, ev_C, ev_X]
      exact ⟨mul_pos dp (hT i hi y hy).1, by nlinarith [(hT i hi y hy).1, (hT i hi y hy).2]⟩
    have e : C ((2 : ℚ) ^ h) * (C (dl h) * X i) = (X i : MvPolynomial s ℚ) := by rw [← mul_assoc, ← C_mul, dl_two, C_1, one_mul]
    obtain ⟨M', b1, b2⟩ := a'.up (p := C (dl h) * X i) (by simp) h (fun y hy => by rw [e, ev_X]; exact hT i hi y hy)
    exact ⟨M', b1, by rwa [e] at b2⟩
  have l1 : M1 ⊆ (M1 ∪ M2) ∪ (M3 ∪ M4) := Finset.subset_union_left.trans Finset.subset_union_left
  have l2 : M2 ⊆ (M1 ∪ M2) ∪ (M3 ∪ M4) := Finset.subset_union_right.trans Finset.subset_union_left
  have l3 : M3 ⊆ (M1 ∪ M2) ∪ (M3 ∪ M4) := Finset.subset_union_left.trans Finset.subset_union_right
  have l4 : M4 ⊆ (M1 ∪ M2) ∪ (M3 ∪ M4) := Finset.subset_union_right.trans Finset.subset_union_right
  have DD := (D1.union D2).union (D3.union D4)
  refine ⟨h, _, DD, fun i => (P1 i (Finset.mem_univ i)).trans l1, fun i hi => l4 (P4 i hi), fun v R => ⟨fun f hf => ?_, fun f hf => ?_⟩⟩
  · have a := R.al_add DD.z ((P2 f hf).trans l2) DD.z DD.z (fun y hy => by rw [ev_mul, hy.1 f hf]; simp)
    rw [R.al_zero DD.z, DD.q R ((P2 f hf).trans l2), ev_mul, ev_C, add_zero] at a
    exact (mul_eq_zero.1 a.symm).resolve_left dp.ne'
  · have a := (R.rg _ (l3 (P3 f hf))).1
    rw [DD.fo v R _ (l3 (P3 f hf)), ev_mul, ev_C] at a
    exact (pos_iff_pos_of_mul_pos a).1 dp

end PT4.Ari
