/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The divisor bound and the number of points of an ellipse in a lattice

HAND PROOF. (1) `card_divisors_le`: for `η > 0` put `t = 2^η - 1`, `K = 1 + 1/t` and `P = 2^(1/η)`. For a prime `p` and `a ≥ 0`: if `p ≥ P`, then `p^η ≥ 2` and `(p^η)^a ≥ 2^a ≥ a + 1`. In all cases
`(p^η)^a ≥ (1 + t)^a ≥ 1 + a t`, so `K (p^η)^a ≥ a + 1`. The product over the primes of `n` gives `τ(n) ≤ K^P n^η`.
(2) `prim_card`: let `Δ` be squarefree, and let `(x_0,y_0)`, `(x,y)`, `(x',y')` be coprime solutions of `x^2 + Δ y^2 = m`. Put `u = x y_0 - x_0 y`, `v = x y_0 + x_0 y`. Then `u v = m (y_0^2 - y^2)`.
Let `d = gcd(m,u)`. Then `m/d` divides `v`. If `(x',y')` has the same `d`, then `d` and `m/d` both divide `D = x y' - x' y`, because `y_0 D` is a combination of the two numbers `u`, and of the two numbers `v`, and `y_0` is
prime to `m`. A number `h` that divides `d` and `m/d` divides `2`: a prime `p > 2` in `h` divides `x`, and `p^2 | m` gives `p^2 | Δ`; and `4 | h` is excluded in the same way. So `m | 2 D`. Since
`(x x' + Δ y y')^2 + Δ D^2 = m^2`, we have `|D| ≤ m`, so `2 D` has at most five values. The number `D` and the sign of `x x' + Δ y y'` determine `(x',y')`. So there are at most `10 τ(m)` coprime solutions.
(3) `conic_card`: a solution with the greatest common divisor `g` gives a coprime solution for `m/g^2`, and a square factor of `Δ` goes into `y`. So for each `Δ ≥ 1`, `m ≥ 1` there are at most `10 τ(m)^2` solutions.

FIDELITY. These lemmas have the part of Section 11 that a cap has few integer zeros and that the number of the divisors is small, with another proof and with other constants. They are steps of the theorem `field_count_four` (module `FieldCountFour`), and `CLAIMS.tsv` has no row for them.
-/

namespace UniquePolytopes.Strength.Conic

open Finset

theorem card_divisors_le (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → ((n.divisors.card : ℕ) : ℝ) ≤ C * (n : ℝ) ^ η := by
  have h2 : (1 : ℝ) < 2 ^ η := Real.one_lt_rpow (by norm_num) hη
  let t : ℝ := 2 ^ η - 1
  have ht : 0 < t := by simp only [t]; linarith
  let K : ℝ := 1 + 1 / t
  have hK : 1 ≤ K := by simp only [K]; have : 0 < 1 / t := by positivity
                        linarith
  obtain ⟨P, hP⟩ := exists_nat_ge ((2 : ℝ) ^ (1 / η))
  refine ⟨K ^ P, one_le_pow₀ hK, fun n hn => ?_⟩
  have loc : ∀ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) ≤ (if p < P then K else 1) * ((p : ℝ) ^ η) ^ n.factorization p := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have p2 : (2 : ℝ) ≤ p := by exact_mod_cast pp.two_le
    have q : (2 : ℝ) ^ η ≤ (p : ℝ) ^ η := Real.rpow_le_rpow (by norm_num) p2 hη.le
    generalize n.factorization p = a
    split_ifs with h
    · have b1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ t by linarith) a
      have b2 : (1 + t) ^ a ≤ ((p : ℝ) ^ η) ^ a := pow_le_pow_left₀ (by linarith) (by simp only [t]; linarith) a
      have b3 : K * (1 + a * t) = 1 + a + (1 / t + a * t) := by simp only [K]; field_simp; ring
      have b4 : (0 : ℝ) ≤ 1 / t + a * t := by positivity
      calc ((a + 1 : ℕ) : ℝ) ≤ K * (1 + a * t) := by rw [b3]; push_cast; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (b1.trans b2) (by linarith)
    · push Not at h
      have h' : (2 : ℝ) ^ (1 / η) ≤ p := hP.trans (by exact_mod_cast h)
      have b1 : (2 : ℝ) ≤ (p : ℝ) ^ η := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ η := by rw [← Real.rpow_mul (by norm_num)]; field_simp; simp
          _ ≤ _ := Real.rpow_le_rpow (by positivity) h' hη.le
      rw [one_mul]
      calc ((a + 1 : ℕ) : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
        _ = (2 : ℝ) ^ a := by push_cast; rfl
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) b1 a
  rw [Nat.card_divisors hn]
  calc ((∏ p ∈ n.primeFactors, (n.factorization p + 1) : ℕ) : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∏ p ∈ n.primeFactors, ((if p < P then K else 1) * ((p : ℝ) ^ η) ^ n.factorization p) := prod_le_prod₀ (fun _ _ => by positivity) loc
    _ = (∏ p ∈ n.primeFactors, (if p < P then K else 1)) * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ η) ^ n.factorization p := prod_mul_distrib
    _ = (∏ p ∈ n.primeFactors, (if p < P then K else 1)) * (n : ℝ) ^ η := by
        congr 1
        have e : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
          rw [Finsupp.prod, Nat.support_factorization]; push_cast; rfl
        conv_rhs => rw [e]
        have pr : ∀ s : Finset ℕ, (∏ p ∈ s, (p : ℝ) ^ n.factorization p) ^ η = ∏ p ∈ s, ((p : ℝ) ^ n.factorization p) ^ η := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert p s hp ih => rw [prod_insert hp, prod_insert hp, Real.mul_rpow (by positivity) (prod_nonneg fun _ _ => by positivity), ih]
        rw [pr]
        refine prod_congr rfl fun p _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        refine pow_le_pow_right₀ hK ?_
        calc _ ≤ (range P).card := card_le_card fun p hp => mem_range.2 (mem_filter.1 hp).2
          _ = P := card_range P

/-- the determinant and the scalar product determine the second solution -/
theorem det_dot {Δ m x y x' y' : ℤ} (h : x ^ 2 + Δ * y ^ 2 = m) :
    x' * m = x * (x * x' + Δ * y * y') - Δ * y * (x * y' - x' * y) ∧ y' * m = x * (x * y' - x' * y) + y * (x * x' + Δ * y * y') := by
  subst h; constructor <;> ring

/-- two coprime solutions in one class: `m` divides `2 D` -/
theorem two_det {Δ m x0 y0 x y x' y' : ℤ} (hΔ : Squarefree Δ) (hm : m ≠ 0) (c0 : IsCoprime x0 y0) (h0 : x0 ^ 2 + Δ * y0 ^ 2 = m) (c : IsCoprime x y) (h : x ^ 2 + Δ * y ^ 2 = m)
    (h' : x' ^ 2 + Δ * y' ^ 2 = m) (e : Int.gcd m (x * y0 - x0 * y) = Int.gcd m (x' * y0 - x0 * y')) : m ∣ 2 * (x * y' - x' * y) := by
  have cop : ∀ {x y : ℤ}, IsCoprime x y → x ^ 2 + Δ * y ^ 2 = m → IsCoprime m y := by
    intro x y c h
    have : IsCoprime (x ^ 2 + y * (Δ * y)) y := (IsCoprime.add_mul_left_left_iff).2 c.pow_left
    rwa [show x ^ 2 + y * (Δ * y) = m by rw [← h]; ring] at this
  have cy0 := cop c0 h0
  have cy := cop c h
  have dv : ∀ {x y : ℤ}, x ^ 2 + Δ * y ^ 2 = m → ∀ {q}, m = (Int.gcd m (x * y0 - x0 * y) : ℤ) * q → q ∣ x * y0 + x0 * y := by
    intro x y h q hq
    obtain ⟨m', u', cg, e1, e2⟩ := Int.exists_gcd_one (m := m) (n := x * y0 - x0 * y) (Int.gcd_pos_of_ne_zero_left _ hm)
    have gne : ((Int.gcd m (x * y0 - x0 * y) : ℕ) : ℤ) ≠ 0 := by
      have := Int.gcd_pos_of_ne_zero_left (x * y0 - x0 * y) hm; omega
    have eq : q = m' := by
      apply mul_left_cancel₀ gne; rw [← hq]; rw [mul_comm]; exact e1
    subst eq
    have k : (x * y0 - x0 * y) * (x * y0 + x0 * y) = m * (y0 ^ 2 - y ^ 2) := by linear_combination y0 ^ 2 * h - y ^ 2 * h0
    have : q ∣ u' * (x * y0 + x0 * y) := by
      refine ⟨y0 ^ 2 - y ^ 2, mul_left_cancel₀ gne ?_⟩
      linear_combination k + (x * y0 + x0 * y) * (-e2) + (y0 ^ 2 - y ^ 2) * e1
    exact (Int.isCoprime_iff_gcd_eq_one.2 cg).dvd_of_dvd_mul_left this
  obtain ⟨q, hq⟩ : ((Int.gcd m (x * y0 - x0 * y) : ℕ) : ℤ) ∣ m := Int.gcd_dvd_left ..
  have v1 := dv h hq
  have v2 := dv h' (e ▸ hq)
  have u1 : ((Int.gcd m (x * y0 - x0 * y) : ℕ) : ℤ) ∣ x * y0 - x0 * y := Int.gcd_dvd_right ..
  have u2 : ((Int.gcd m (x * y0 - x0 * y) : ℕ) : ℤ) ∣ x' * y0 - x0 * y' := e ▸ Int.gcd_dvd_right ..
  generalize ((Int.gcd m (x * y0 - x0 * y) : ℕ) : ℤ) = d at *
  have D1 : d ∣ x * y' - x' * y := by
    have : d ∣ y0 * (x * y' - x' * y) := by
      have := dvd_sub (u1.mul_left y') (u2.mul_left y)
      rwa [show y' * (x * y0 - x0 * y) - y * (x' * y0 - x0 * y') = y0 * (x * y' - x' * y) by ring] at this
    exact (cy0.of_isCoprime_of_dvd_left ⟨q, hq⟩).dvd_of_dvd_mul_left this
  have D2 : q ∣ x * y' - x' * y := by
    have : q ∣ y0 * (x * y' - x' * y) := by
      have := dvd_sub (v1.mul_left y') (v2.mul_left y)
      rwa [show y' * (x * y0 + x0 * y) - y * (x' * y0 + x0 * y') = y0 * (x * y' - x' * y) by ring] at this
    exact (cy0.of_isCoprime_of_dvd_left ⟨d, by rw [hq]; ring⟩).dvd_of_dvd_mul_left this
  -- the common divisors of `d` and `q`
  have two : ∀ h : ℤ, h ∣ d → h ∣ q → h ∣ 2 * x := by
    intro h hd hq'
    have : h ∣ y0 * (2 * x) := by
      have := dvd_add (hd.trans u1) (hq'.trans v1)
      rwa [show x * y0 - x0 * y + (x * y0 + x0 * y) = y0 * (2 * x) by ring] at this
    exact (cy0.of_isCoprime_of_dvd_left (hd.trans ⟨q, hq⟩)).dvd_of_dvd_mul_left this
  have nosq : ∀ p : ℤ, p ^ 2 ∣ m → p ∣ x → IsUnit p := by
    intro p h1 h2
    have h3 : p ^ 2 ∣ Δ * y ^ 2 := by
      have := dvd_sub h1 (pow_dvd_pow_of_dvd h2 2)
      rwa [← h, add_sub_cancel_left] at this
    have h4 : p ^ 2 ∣ Δ := (IsCoprime.pow_right (cy.of_isCoprime_of_dvd_left h1)).dvd_of_dvd_mul_right h3
    exact hΔ p (by rwa [← pow_two])
  have g2 : ((Int.gcd d q : ℕ) : ℤ) ∣ 2 := by
    have gd : ((Int.gcd d q : ℕ) : ℤ) ∣ d := Int.gcd_dvd_left ..
    have gq : ((Int.gcd d q : ℕ) : ℤ) ∣ q := Int.gcd_dvd_right ..
    have gm : ((Int.gcd d q : ℕ) : ℤ) ^ 2 ∣ m := by rw [hq, pow_two]; exact mul_dvd_mul gd gq
    have gx := two _ gd gq
    generalize ((Int.gcd d q : ℕ) : ℤ) = g at *
    rcases Int.even_or_odd g with ⟨k, hk⟩ | ho
    · have h1 : k ∣ x := by
        have : 2 * k ∣ 2 * x := by rw [two_mul, ← hk]; exact gx
        exact Int.dvd_of_mul_dvd_mul_left (by norm_num) this
      have := nosq k ((pow_dvd_pow_of_dvd ⟨2, by rw [hk]; ring⟩ 2).trans gm) h1
      rw [hk, ← two_mul]
      exact (this.mul_left_dvd (a := (2 : ℤ))).2 dvd_rfl |> fun h => by simpa [mul_comm] using h
    · have h1 : g ∣ x := by
        have : IsCoprime g 2 := by
          obtain ⟨k, hk⟩ := ho
          exact ⟨1, -k, by rw [hk]; ring⟩
        exact this.dvd_of_dvd_mul_left gx
      exact (nosq g gm h1).dvd
  obtain ⟨r, s, hrs⟩ : ∃ r s : ℤ, ((Int.gcd d q : ℕ) : ℤ) = d * r + q * s := ⟨_, _, Int.gcd_eq_gcd_ab d q⟩
  obtain ⟨k, hk⟩ := g2
  obtain ⟨i, hi⟩ := D1
  obtain ⟨j, hj⟩ := D2
  refine ⟨k * (r * j + s * i), ?_⟩
  rw [hk, hrs, hq]
  linear_combination k * (d * r) * hj + k * (q * s) * hi

theorem prim_card {Δ : ℤ} (hΔ : Squarefree Δ) (h1 : 1 ≤ Δ) {m : ℕ} (hm : m ≠ 0) (S : Finset (ℤ × ℤ)) (hS : ∀ p ∈ S, IsCoprime p.1 p.2 ∧ p.1 ^ 2 + Δ * p.2 ^ 2 = m) :
    S.card ≤ 10 * m.divisors.card := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨p0, h0⟩
  · simp
  obtain ⟨c0, e0⟩ := hS p0 h0
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  have mpos : (0 : ℤ) < m := by positivity
  refine card_le_mul_card_image_of_maps_to (f := fun p : ℤ × ℤ => Int.gcd m (p.1 * p0.2 - p0.1 * p.2)) (t := m.divisors) (fun p _ => ?_) 10 fun d _ => ?_
  · rw [Nat.mem_divisors]
    exact ⟨by have := Int.gcd_dvd_left (a := (m : ℤ)) (b := p.1 * p0.2 - p0.1 * p.2); exact_mod_cast this, hm⟩
  · rcases (S.filter fun p => Int.gcd m (p.1 * p0.2 - p0.1 * p.2) = d).eq_empty_or_nonempty with he | ⟨p, hp⟩
    · rw [he]; simp
    obtain ⟨pS, pd⟩ := mem_filter.1 hp
    obtain ⟨c, e⟩ := hS p pS
    have key : ∀ q ∈ S.filter (fun p => Int.gcd m (p.1 * p0.2 - p0.1 * p.2) = d), ∃ k : ℤ, 2 * (p.1 * q.2 - q.1 * p.2) = m * k ∧ -2 ≤ k ∧ k ≤ 2 := by
      intro q hq
      obtain ⟨qS, qd⟩ := mem_filter.1 hq
      obtain ⟨-, e'⟩ := hS q qS
      obtain ⟨k, hk⟩ := two_det hΔ hm' c0 e0 c e e' (by rw [pd, qd])
      have bd : (p.1 * q.1 + Δ * p.2 * q.2) ^ 2 + Δ * (p.1 * q.2 - q.1 * p.2) ^ 2 = (m : ℤ) ^ 2 := by
        rw [pow_two (m : ℤ)]; nth_rewrite 1 [← e]; rw [← e']; ring
      have b2 : (p.1 * q.2 - q.1 * p.2) ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith [sq_nonneg (p.1 * q.1 + Δ * p.2 * q.2), sq_nonneg (p.1 * q.2 - q.1 * p.2)]
      have b3 := abs_le_of_sq_le_sq' b2 mpos.le
      refine ⟨k, hk, ?_, ?_⟩ <;> nlinarith
    choose! κ hκ using key
    calc _ ≤ (Finset.Icc (-2 : ℤ) 2 ×ˢ (Finset.univ : Finset Bool)).card := by
          refine card_le_card_of_injOn (fun q => (κ q, decide (0 ≤ p.1 * q.1 + Δ * p.2 * q.2))) (fun q hq => ?_) fun q hq q' hq' eq => ?_
          · obtain ⟨-, a, b⟩ := hκ q hq
            exact mem_product.2 ⟨mem_Icc.2 ⟨a, b⟩, mem_univ _⟩
          · obtain ⟨a, -, -⟩ := hκ q hq
            obtain ⟨a', -, -⟩ := hκ q' hq'
            simp only [Prod.mk.injEq, decide_eq_decide] at eq
            obtain ⟨eq1, eq2⟩ := eq
            rw [eq1] at a
            have D : p.1 * q.2 - q.1 * p.2 = p.1 * q'.2 - q'.1 * p.2 := by linarith
            obtain ⟨-, f⟩ := hS q (mem_filter.1 hq).1
            obtain ⟨-, f'⟩ := hS q' (mem_filter.1 hq').1
            have sq : (p.1 * q.1 + Δ * p.2 * q.2) ^ 2 = (p.1 * q'.1 + Δ * p.2 * q'.2) ^ 2 := by
              have b1 : (p.1 * q.1 + Δ * p.2 * q.2) ^ 2 + Δ * (p.1 * q.2 - q.1 * p.2) ^ 2 = (m : ℤ) * m := by nth_rewrite 1 [← e]; rw [← f]; ring
              have b2 : (p.1 * q'.1 + Δ * p.2 * q'.2) ^ 2 + Δ * (p.1 * q'.2 - q'.1 * p.2) ^ 2 = (m : ℤ) * m := by nth_rewrite 1 [← e]; rw [← f']; ring
              rw [D] at b1; linarith
            have E : p.1 * q.1 + Δ * p.2 * q.2 = p.1 * q'.1 + Δ * p.2 * q'.2 := by
              rcases sq_eq_sq_iff_eq_or_eq_neg.1 sq with h | h
              · exact h
              · by_cases h3 : 0 ≤ p.1 * q.1 + Δ * p.2 * q.2
                · have := eq2.1 h3; linarith
                · have : ¬ 0 ≤ p.1 * q'.1 + Δ * p.2 * q'.2 := fun k => h3 (eq2.2 k)
                  push Not at h3 this; linarith
            obtain ⟨i1, i2⟩ := det_dot (x' := q.1) (y' := q.2) e
            obtain ⟨j1, j2⟩ := det_dot (x' := q'.1) (y' := q'.2) e
            rw [E, D] at i1 i2
            exact Prod.ext (mul_right_cancel₀ hm' (i1.trans j1.symm)) (mul_right_cancel₀ hm' (i2.trans j2.symm))
      _ = 10 := by rw [card_product]; rfl

theorem sqfree_card {Δ : ℤ} (hΔ : Squarefree Δ) (h1 : 1 ≤ Δ) {m : ℕ} (hm : m ≠ 0) (S : Finset (ℤ × ℤ)) (hS : ∀ p ∈ S, p.1 ^ 2 + Δ * p.2 ^ 2 = m) :
    S.card ≤ 10 * m.divisors.card ^ 2 := by
  classical
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  have gdv : ∀ p ∈ S, (Int.gcd p.1 p.2 : ℤ) ^ 2 ∣ m := by
    intro p hp
    obtain ⟨a, ha⟩ : (Int.gcd p.1 p.2 : ℤ) ∣ p.1 := Int.gcd_dvd_left ..
    obtain ⟨b, hb⟩ : (Int.gcd p.1 p.2 : ℤ) ∣ p.2 := Int.gcd_dvd_right ..
    refine ⟨a ^ 2 + Δ * b ^ 2, ?_⟩
    rw [← hS p hp]
    calc _ = ((Int.gcd p.1 p.2 : ℤ) * a) ^ 2 + Δ * ((Int.gcd p.1 p.2 : ℤ) * b) ^ 2 := by rw [← ha, ← hb]
      _ = _ := by ring
  have := card_le_mul_card_image_of_maps_to (f := fun p : ℤ × ℤ => Int.gcd p.1 p.2) (s := S) (t := m.divisors) (fun p hp => by
    rw [Nat.mem_divisors]
    refine ⟨?_, hm⟩
    have h := gdv p hp
    have : (Int.gcd p.1 p.2) ^ 2 ∣ m := by exact_mod_cast h
    exact (Dvd.intro_left _ (by rw [pow_two])).trans this) (10 * m.divisors.card) fun g _ => ?_
  · calc _ ≤ _ := this
      _ = _ := by ring
  · let F := S.filter fun p => Int.gcd p.1 p.2 = g
    show F.card ≤ _
    rcases F.eq_empty_or_nonempty with he | ⟨p, hp⟩
    · rw [he]; simp
    obtain ⟨pS, pg⟩ := mem_filter.1 hp
    obtain ⟨m', hm2⟩ : g ^ 2 ∣ m := by have := gdv p pS; rw [pg] at this; exact_mod_cast this
    have g0 : g ≠ 0 := by rintro rfl; exact hm (by rw [hm2]; ring)
    have m0 : m' ≠ 0 := by rintro rfl; exact hm (by rw [hm2]; ring)
    have g0' : (g : ℤ) ≠ 0 := by exact_mod_cast g0
    have im : F.card = (F.image fun p : ℤ × ℤ => (p.1 / g, p.2 / g)).card := by
      refine (card_image_of_injOn fun q hq q' hq' e => ?_).symm
      have a := (mem_filter.1 hq).2
      have a' := (mem_filter.1 hq').2
      simp only [Prod.mk.injEq] at e
      have d1 : (g : ℤ) ∣ q.1 := a ▸ Int.gcd_dvd_left ..
      have d2 : (g : ℤ) ∣ q.2 := a ▸ Int.gcd_dvd_right ..
      have d3 : (g : ℤ) ∣ q'.1 := a' ▸ Int.gcd_dvd_left ..
      have d4 : (g : ℤ) ∣ q'.2 := a' ▸ Int.gcd_dvd_right ..
      refine Prod.ext ?_ ?_
      · rw [← Int.ediv_mul_cancel d1, e.1, Int.ediv_mul_cancel d3]
      · rw [← Int.ediv_mul_cancel d2, e.2, Int.ediv_mul_cancel d4]
    rw [im]
    refine (prim_card hΔ h1 m0 _ fun q hq => ?_).trans (Nat.mul_le_mul_left _ (card_le_card (Nat.divisors_subset_of_dvd hm ⟨g ^ 2, by rw [hm2]; ring⟩)))
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨pS, pg⟩ := mem_filter.1 hp
    obtain ⟨a, ha⟩ : (g : ℤ) ∣ p.1 := pg ▸ Int.gcd_dvd_left ..
    obtain ⟨b, hb⟩ : (g : ℤ) ∣ p.2 := pg ▸ Int.gcd_dvd_right ..
    have e1 : p.1 / g = a := by rw [ha]; exact Int.mul_ediv_cancel_left _ g0'
    have e2 : p.2 / g = b := by rw [hb]; exact Int.mul_ediv_cancel_left _ g0'
    refine ⟨?_, ?_⟩
    · show IsCoprime (p.1 / g) (p.2 / g)
      rw [Int.isCoprime_iff_gcd_eq_one, ← pg]
      exact Int.gcd_div_gcd_div_gcd (by rw [pg]; omega)
    · show (p.1 / g) ^ 2 + Δ * (p.2 / g) ^ 2 = m'
      rw [e1, e2]
      have h := hS p pS
      rw [ha, hb, hm2] at h
      push_cast at h
      apply mul_left_cancel₀ (pow_ne_zero 2 g0')
      linear_combination h

/-- **The points of one ellipse.** For `Δ ≥ 1` and `m ≥ 1` the equation `x^2 + Δ y^2 = m` has at most `10 τ(m)^2` integer solutions. -/
theorem conic_card {Δ : ℕ} (h1 : 1 ≤ Δ) {m : ℕ} (hm : m ≠ 0) (S : Finset (ℤ × ℤ)) (hS : ∀ p ∈ S, p.1 ^ 2 + (Δ : ℤ) * p.2 ^ 2 = m) :
    S.card ≤ 10 * m.divisors.card ^ 2 := by
  classical
  obtain ⟨a, b, hab, ha⟩ := Nat.sq_mul_squarefree Δ
  have b0 : (b : ℤ) ≠ 0 := by rintro h; have : b = 0 := by exact_mod_cast h
                              subst this; omega
  have a1 : 1 ≤ a := by rcases Nat.eq_zero_or_pos a with rfl | h; · omega
                        · exact h
  have im : S.card = (S.image fun p : ℤ × ℤ => (p.1, (b : ℤ) * p.2)).card := by
    refine (card_image_of_injOn fun q _ q' _ e => ?_).symm
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1 (mul_left_cancel₀ b0 e.2)
  rw [im]
  refine sqfree_card (Δ := (a : ℤ)) (Int.squarefree_natCast.2 ha) (by exact_mod_cast a1) hm _ fun q hq => ?_
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
  rw [← hS p hp, ← hab]; push_cast; ring

/-- the same for an ellipse `A x^2 + B y^2 + C x + D y = E` with integer coefficients -/
theorem ellipse_card {A B C D E : ℤ} (hA : 0 < A) (hB : 0 < B) (S : Finset (ℤ × ℤ)) (hS : ∀ p ∈ S, A * p.1 ^ 2 + B * p.2 ^ 2 + C * p.1 + D * p.2 = E) :
    S.card ≤ 1 + 10 * (B * (4 * A * B * E + B * C ^ 2 + A * D ^ 2)).toNat.divisors.card ^ 2 := by
  classical
  have im : S.card = (S.image fun p : ℤ × ℤ => (B * (2 * A * p.1 + C), 2 * B * p.2 + D)).card := by
    refine (card_image_of_injOn fun q _ q' _ e => ?_).symm
    simp only [Prod.mk.injEq] at e
    refine Prod.ext ?_ ?_
    · have := mul_left_cancel₀ hB.ne' e.1
      exact mul_left_cancel₀ (show (2 * A : ℤ) ≠ 0 by positivity) (by linarith)
    · exact mul_left_cancel₀ (show (2 * B : ℤ) ≠ 0 by positivity) (by linarith [e.2])
  have eqn : ∀ q ∈ S.image fun p : ℤ × ℤ => (B * (2 * A * p.1 + C), 2 * B * p.2 + D), q.1 ^ 2 + (A * B) * q.2 ^ 2 = B * (4 * A * B * E + B * C ^ 2 + A * D ^ 2) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    rw [← hS p hp]; ring
  rw [im]
  generalize (S.image fun p : ℤ × ℤ => (B * (2 * A * p.1 + C), 2 * B * p.2 + D)) = S' at eqn
  generalize B * (4 * A * B * E + B * C ^ 2 + A * D ^ 2) = m at eqn
  have hAB : 0 < A * B := by positivity
  rcases S'.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp
  have m0 : 0 ≤ m := by rw [← eqn q hq]; positivity
  rcases m0.eq_or_lt with h | h
  · have : S' ⊆ {(0, 0)} := by
      intro p hp
      have e := eqn p hp
      rw [← h] at e
      have a : p.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2, mul_nonneg hAB.le (sq_nonneg p.2)]
      have b : p.2 ^ 2 = 0 := by
        have : A * B * p.2 ^ 2 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hAB.ne'
      rw [mem_singleton]
      exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 a) (pow_eq_zero_iff two_ne_zero |>.1 b)
    have := card_le_card this
    rw [card_singleton] at this; omega
  · have := conic_card (Δ := (A * B).toNat) (by omega) (m := m.toNat) (by omega) S' fun p hp => by
      rw [Int.toNat_of_nonneg hAB.le, Int.toNat_of_nonneg m0]; exact eqn p hp
    omega

end UniquePolytopes.Strength.Conic

#print axioms UniquePolytopes.Strength.Conic.card_divisors_le
#print axioms UniquePolytopes.Strength.Conic.ellipse_card
