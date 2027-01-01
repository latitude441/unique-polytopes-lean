/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Defs
public import Library.CapsPyramids.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

The file contains the arithmetic that turns a construction with free parameters into the lower bound N^((D(k-1) - e)N) for the number of combinatorial types with exactly N vertices. All divisions of naturals are integer quotients.

root. Put c = (9600k)^k (P+1). Let r be the least natural with Pn + 2 <= r^k. Then r >= 2, and by minimality (r-1)^k < Pn + 2, so r^k <= 2^k (r-1)^k <= 2^k (P+1) n. Hence (4800 k r)^k <= c n <= n^2 <= n^k, because C c <= n and k >= 2; so 4800 k r <= n. Also (2k)^k <= c <= n <= r^k gives 2k <= r. Put L = floor(n/16), W = 300 k r and q = floor(L/W); q >= 1. From n <= 16 W (q+1) <= 4800 k r (2q+1) and the bound of (4800 k r)^k by c n we get n^k <= c n (2q+1)^k, that is n^(k-1) <= c (2q+1)^k. Next 6300 k^2 q <= 4800 k (2k) q <= 4800 k r q = 16 W q <= n. Since r (300 k q) = W q <= L, the quotient floor(L/(300 k q)) is at least r, and its k-th power is at least Pn + 2. Finally C c <= n <= n^(k-1) <= c (2q+1)^k gives C <= (2q+1)^k.

big. Put l = log N > 0 and u = log De. From N^E <= De S, log S >= E l - u. Let X = max(N - M - a, 0). The inequality A N <= (A+B)(M+a) gives (A+B) X <= B N, so E X <= e N/2 by 2BE <= e(A+B). As 4((a+f)E + f + 1) <= e N, also X + a + f <= N, so M - f >= N - X - a - f >= 0, in particular f <= M. Then (M-f) log S >= (N - X - a - f)(E l - u) >= E N l - (E X + (a+f) E) l - N u. The three losses, together with (f+1) l, are at most e N l/2 + e N l/4 + e N l/4. So (M-f) log S >= (E - e) N l + (f+1) l, and exponentiation gives the claim.

many_of_core. CoreP is the hypothesis that a construction exists: for each prime n >= 200 with (D+1)! < n, each q >= 1 with 6300 k^2 q <= n, each M with M + 2 <= floor(floor(n/16)/(300 k q))^k, and naturals S, K with C S <= (2q+1)^(Dk) and K (Bn + a + M S)^f <= S^M, there are K projectively unique d-polytopes with Bn + a + M vertices that are pairwise not combinatorially equivalent. Given e > 0 put e' = min(e, 1) and E = D(k-1), choose A with 2BE <= e'(A+B), put P = 2(A+B), and let De be the resulting constant P^E c^D 2C. For large N take m = floor(N/P), a prime n with m < n <= 2m (Bertrand), the number q of root, M = N - (Bn + a) and S = floor((2q+1)^(Dk)/C). The auxiliary lemma params checks the size conditions of CoreP and of big; big gives N^((E-e')N) N^(f+1) <= S^(M-f); the auxiliary lemma quot takes K = floor(S^M/(Bn + a + M S)^f), which is at least N^((E-e')N) because Bn + a + M S <= N S. Then CoreP gives the polytopes, and N^((E-e)N) <= N^((E-e')N).

=== STATEMENTS
* root : Let k >= 2, P >= 2, C >= 1 and n be naturals with C (9600k)^k (P+1) + 200 <= n. There is a natural q >= 1 with 6300 k^2 q <= n, P n + 2 <= (floor(floor(n/16)/(300 k q)))^k, n^(k-1) <= (9600k)^k (P+1) (2q+1)^k and C <= (2q+1)^k.
  Reader verdict: FAITHFUL
* big : Let E, A, B, a, f, N, M, S, De be naturals and e a real number with 0 < e <= 1, E >= 1, A >= 1, 2BE <= e(A+B), AN <= (A+B)(M+a), N^E <= De S, S >= 1, De >= 1, N >= 2, 4((a+f)E + f + 1) <= e N and 4 log De <= e log N (natural logarithm). Then f <= M and N^((E-e)N) N^(f+1) <= S^(M-f), where the first power has a real exponent.
  Reader verdict: FAITHFUL
* many_of_core : Let k >= 2, D >= 1, B >= 1, C >= 1, a, f, d be naturals and assume CoreP k D B a f C d: for all naturals n, q, M, S, K with n prime, n >= 200, (D+1)! < n, q >= 1, 6300 k^2 q <= n, C S <= (2q+1)^(Dk), M + 2 <= (floor(floor(n/16)/(300 k q)))^k and K (Bn + a + M S)^f <= S^M, there are K projectively unique d-polytopes with Bn + a + M vertices, pairwise not combinatorially equivalent. Then for every real e > 0 there is N0 such that for all N >= N0 there are K with N^((D(k-1) - e)N) <= K and K projectively unique d-polytopes with exactly N vertices, pairwise not combinatorially equivalent.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap

namespace DAr

/-- (1): the numbers r and q for a given n -/
theorem root (k P C n : ℕ) (hk : 2 ≤ k) (hP : 2 ≤ P) (hC : 1 ≤ C) (hn : C * ((9600 * k) ^ k * (P + 1)) + 200 ≤ n) :
    ∃ q : ℕ, 1 ≤ q ∧ 6300 * k ^ 2 * q ≤ n ∧ P * n + 2 ≤ (n / 16 / (300 * k * q)) ^ k ∧ n ^ (k - 1) ≤ (9600 * k) ^ k * (P + 1) * (2 * q + 1) ^ k ∧ C ≤ (2 * q + 1) ^ k := by
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = (9600 * k) ^ k * (P + 1) := ⟨_, rfl⟩
  rw [← hc1] at hn ⊢
  have hk0 : k ≠ 0 := by omega
  have hc0 : 1 ≤ c1 := by rw [hc1]; exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
  have hcn : c1 ≤ n := by have := Nat.le_mul_of_pos_left c1 hC; omega
  -- the least r
  have hex : ∃ r : ℕ, P * n + 2 ≤ r ^ k := ⟨P * n + 2, Nat.le_self_pow hk0 _⟩
  obtain ⟨r, hr, hmin⟩ : ∃ r : ℕ, P * n + 2 ≤ r ^ k ∧ ∀ s < r, ¬ P * n + 2 ≤ s ^ k := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  have hr2 : 2 ≤ r := by
    by_contra h
    have h1 : r ^ k ≤ 1 ^ k := Nat.pow_le_pow_left (by omega) k
    rw [one_pow] at h1; omega
  have hr3 : r ^ k ≤ 2 ^ k * ((P + 1) * n) := by
    have h1 := hmin (r - 1) (by omega)
    calc r ^ k ≤ (2 * (r - 1)) ^ k := Nat.pow_le_pow_left (by omega) k
      _ = 2 ^ k * (r - 1) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * ((P + 1) * n) := Nat.mul_le_mul_left _ (by rw [Nat.add_mul]; omega)
  have hr4 : (4800 * k * r) ^ k ≤ c1 * n := by
    calc (4800 * k * r) ^ k = (4800 * k) ^ k * r ^ k := mul_pow _ _ _
      _ ≤ (4800 * k) ^ k * (2 ^ k * ((P + 1) * n)) := Nat.mul_le_mul_left _ hr3
      _ = (4800 * k * 2) ^ k * (P + 1) * n := by rw [mul_pow (4800 * k) 2]; ring
      _ = c1 * n := by rw [hc1, show 4800 * k * 2 = 9600 * k by ring]
  have hr5 : 4800 * k * r ≤ n := by
    refine (Nat.pow_le_pow_iff_left hk0).1 (hr4.trans ?_)
    calc c1 * n ≤ n * n := Nat.mul_le_mul_right _ hcn
      _ = n ^ 2 := (sq n).symm
      _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
  have hr6 : 2 * k ≤ r := by
    refine (Nat.pow_le_pow_iff_left hk0).1 ?_
    calc (2 * k) ^ k ≤ (9600 * k) ^ k := Nat.pow_le_pow_left (by omega) k
      _ ≤ c1 := by rw [hc1]; exact Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ P * n + 2 := by have := Nat.le_mul_of_pos_left n (show 0 < P by omega); omega
      _ ≤ r ^ k := hr
  -- the number q
  obtain ⟨L, hL⟩ : ∃ L, L = n / 16 := ⟨_, rfl⟩
  rw [← hL]
  obtain ⟨W, hW⟩ : ∃ W, W = 300 * k * r := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; exact Nat.mul_pos (by omega) (by omega)
  have hWn : 16 * W ≤ n := by calc 16 * W = 4800 * k * r := by rw [hW]; ring
                                _ ≤ n := hr5
  obtain ⟨q, hq⟩ : ∃ q, q = L / W := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq, Nat.le_div_iff_mul_le hW0]; omega
  have hq2 : W * q ≤ L := by rw [hq]; exact Nat.mul_div_le L W
  have hq3 : L < W * (q + 1) := by rw [hq]; exact Nat.lt_mul_div_succ L hW0
  have h16 : 16 * L ≤ n := by omega
  have hkq : 0 < 300 * k * q := Nat.mul_pos (by omega) (by omega)
  have h7 : n ≤ 4800 * k * r * (2 * q + 1) := by
    calc n ≤ 16 * (L + 1) := by omega
      _ ≤ 16 * (W * (q + 1)) := Nat.mul_le_mul_left _ hq3
      _ ≤ 16 * (W * (2 * q + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 4800 * k * r * (2 * q + 1) := by rw [hW]; ring
  have h8 : n ^ (k - 1) ≤ c1 * (2 * q + 1) ^ k := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ (by omega)
    calc n * n ^ (k - 1) = n ^ k := mul_pow_sub_one hk0 n
      _ ≤ (4800 * k * r * (2 * q + 1)) ^ k := Nat.pow_le_pow_left h7 k
      _ = (4800 * k * r) ^ k * (2 * q + 1) ^ k := mul_pow _ _ _
      _ ≤ c1 * n * (2 * q + 1) ^ k := Nat.mul_le_mul_right _ hr4
      _ = n * (c1 * (2 * q + 1) ^ k) := by ring
  refine ⟨q, hq1, ?_, ?_, h8, ?_⟩
  · calc 6300 * k ^ 2 * q ≤ 9600 * k ^ 2 * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
      _ = 4800 * k * (2 * k) * q := by ring
      _ ≤ 4800 * k * r * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr6)
      _ = 16 * (W * q) := by rw [hW]; ring
      _ ≤ 16 * L := Nat.mul_le_mul_left _ hq2
      _ ≤ n := h16
  · refine hr.trans (Nat.pow_le_pow_left ?_ k)
    rw [Nat.le_div_iff_mul_le hkq]
    calc r * (300 * k * q) = W * q := by rw [hW]; ring
      _ ≤ L := hq2
  · refine Nat.le_of_mul_le_mul_left (c := c1) ?_ (by omega)
    calc c1 * C ≤ n := by rw [Nat.mul_comm]; omega
      _ ≤ n ^ (k - 1) := Nat.le_self_pow (by omega) n
      _ ≤ _ := h8

/-- (2): the numbers n, q, M, S for given A and N -/
theorem params (k D B a C A N : ℕ) (hk : 2 ≤ k) (hD : 1 ≤ D) (hB : 1 ≤ B) (hC : 1 ≤ C) (hA : 1 ≤ A)
    (hN : 2 * (A + B) * (C * ((9600 * k) ^ k * (2 * (A + B) + 1)) + 200 + (D + 1).factorial + a + 1) ≤ N) :
    ∃ n q M S : ℕ, n.Prime ∧ 200 ≤ n ∧ (D + 1).factorial < n ∧ 1 ≤ q ∧ 6300 * k ^ 2 * q ≤ n ∧ C * S ≤ (2 * q + 1) ^ (D * k) ∧ M + 2 ≤ (n / 16 / (300 * k * q)) ^ k ∧
      N = B * n + a + M ∧ A * N ≤ (A + B) * (M + a) ∧ 1 ≤ S ∧
      N ^ (D * (k - 1)) ≤ (2 * (A + B)) ^ (D * (k - 1)) * ((9600 * k) ^ k * (2 * (A + B) + 1)) ^ D * (2 * C) * S := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2 * (A + B) := ⟨_, rfl⟩
  rw [← hP] at hN ⊢
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = (9600 * k) ^ k * (P + 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = N / P := ⟨_, rfl⟩
  have hP0 : 0 < P := by omega
  have hm1 : C * ((9600 * k) ^ k * (P + 1)) + 200 + (D + 1).factorial + a + 1 ≤ m := by rw [hm, Nat.le_div_iff_mul_le hP0, Nat.mul_comm]; exact hN
  have hm2 : P * m ≤ N := by rw [hm]; exact Nat.mul_div_le N _
  have hm3 : N < P * (m + 1) := by rw [hm]; exact Nat.lt_mul_div_succ N hP0
  obtain ⟨n, hp, hn1, hn2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hnN : (A + B) * n ≤ N := by
    calc (A + B) * n ≤ (A + B) * (2 * m) := Nat.mul_le_mul_left _ hn2
      _ = P * m := by rw [hP]; ring
      _ ≤ N := hm2
  have hNn : N < P * n := lt_of_lt_of_le hm3 (Nat.mul_le_mul_left _ hn1)
  obtain ⟨q, hq1, hq2, hq3, hq4, hq5⟩ := root k P C n hk (by omega) hC (by omega)
  have ha : B * n + a ≤ N := by
    have h1 : n ≤ A * n := Nat.le_mul_of_pos_left _ hA
    rw [Nat.add_mul] at hnN; omega
  obtain ⟨M, hM⟩ : ∃ M, N = B * n + a + M := ⟨N - (B * n + a), by omega⟩
  have hSk : C ≤ (2 * q + 1) ^ (D * k) := by
    refine hq5.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ hD))
  obtain ⟨S, hS⟩ : ∃ S, S = (2 * q + 1) ^ (D * k) / C := ⟨_, rfl⟩
  have hS1 : C * S ≤ (2 * q + 1) ^ (D * k) := by rw [hS]; exact Nat.mul_div_le _ _
  have hS2 : (2 * q + 1) ^ (D * k) < C * (S + 1) := by rw [hS]; exact Nat.lt_mul_div_succ _ hC
  have hS3 : 1 ≤ S := by rw [hS, Nat.le_div_iff_mul_le hC]; omega
  have hS4 : (2 * q + 1) ^ (D * k) ≤ 2 * C * S := by
    calc (2 * q + 1) ^ (D * k) ≤ C * (S + 1) := hS2.le
      _ ≤ C * (2 * S) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * C * S := by ring
  refine ⟨n, q, M, S, hp, by omega, by omega, hq1, hq2, hS1, by omega, hM, ?_, hS3, ?_⟩
  · have e : (A + B) * N = B * ((A + B) * n) + (A + B) * (M + a) := by rw [hM]; ring
    have e' : (A + B) * N = A * N + B * N := by ring
    have h1 := Nat.mul_le_mul_left B hnN
    omega
  · rw [← hc1] at hq4 ⊢
    calc N ^ (D * (k - 1)) ≤ (P * n) ^ (D * (k - 1)) := Nat.pow_le_pow_left hNn.le _
      _ = P ^ (D * (k - 1)) * (n ^ (k - 1)) ^ D := by rw [mul_pow, ← pow_mul n, Nat.mul_comm (k - 1) D]
      _ ≤ P ^ (D * (k - 1)) * (c1 * (2 * q + 1) ^ k) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq4 D)
      _ = P ^ (D * (k - 1)) * c1 ^ D * (2 * q + 1) ^ (D * k) := by rw [mul_pow, ← pow_mul (2 * q + 1), Nat.mul_comm k D, Nat.mul_assoc]
      _ ≤ P ^ (D * (k - 1)) * c1 ^ D * (2 * C * S) := Nat.mul_le_mul_left _ hS4
      _ = P ^ (D * (k - 1)) * c1 ^ D * (2 * C) * S := by ring

/-- (3): the logarithmic inequality -/
theorem big (E A B a f N M S De : ℕ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) (hE : 1 ≤ E) (hA : 1 ≤ A) (hAB : 2 * (B * E : ℝ) ≤ ε * (A + B)) (hM : A * N ≤ (A + B) * (M + a))
    (hS : N ^ E ≤ De * S) (hS1 : 1 ≤ S) (hD : 1 ≤ De) (hN0 : 2 ≤ N)
    (hN1 : 4 * (((a : ℝ) + f) * E + f + 1) ≤ ε * N) (hN2 : 4 * Real.log De ≤ ε * Real.log N) :
    f ≤ M ∧ (N : ℝ) ^ (((E : ℝ) - ε) * N) * (N : ℝ) ^ (f + 1) ≤ (S : ℝ) ^ (M - f) := by
  have hN0' : (2 : ℝ) ≤ N := by exact_mod_cast hN0
  have hNp : (0 : ℝ) < N := by linarith
  have hSp : (0 : ℝ) < S := by exact_mod_cast hS1
  have hDp : (0 : ℝ) < De := by exact_mod_cast hD
  have hE' : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hB' : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hf' : (0 : ℝ) ≤ f := Nat.cast_nonneg _
  obtain ⟨l, hl'⟩ : ∃ l, l = Real.log N := ⟨_, rfl⟩
  obtain ⟨d, hd'⟩ : ∃ d, d = Real.log De := ⟨_, rfl⟩
  have hl : 0 < l := by rw [hl']; exact Real.log_pos (by linarith)
  have hd : 0 ≤ d := by rw [hd']; exact Real.log_nonneg (by exact_mod_cast hD)
  rw [← hl', ← hd'] at hN2
  -- log S >= E log N - log De
  have hs : E * l - d ≤ Real.log S := by
    have h2 : (N : ℝ) ^ E ≤ De * S := by exact_mod_cast hS
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul hDp.ne' hSp.ne'] at h3
    rw [hl', hd']; linarith
  -- E (N - M - a) <= (eps / 2) N
  have hMr : (E : ℝ) * (N - M - a) ≤ ε / 2 * N := by
    have h2 : (A : ℝ) * N ≤ (A + B) * (M + a) := by exact_mod_cast hM
    have h3 : (0 : ℝ) < (A : ℝ) + B := by linarith
    have h4 : 2 * (B * E : ℝ) * N ≤ ε * (A + B) * N := mul_le_mul_of_nonneg_right hAB hNp.le
    have h5 : ((A : ℝ) + B) * (N - M - a) ≤ B * N := by linarith
    have h6 : (E : ℝ) * (((A : ℝ) + B) * (N - M - a)) ≤ E * (B * N) := mul_le_mul_of_nonneg_left h5 (by linarith)
    refine le_of_mul_le_mul_left ?_ h3
    linarith
  -- X = N - M - a, X <= N / 2
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = max ((N : ℝ) - M - a) 0 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; exact le_max_right _ _
  have hX1 : (N : ℝ) - M - a ≤ X := by rw [hX]; exact le_max_left _ _
  have hX2 : (E : ℝ) * X ≤ ε / 2 * N := by
    rw [hX]; rcases max_choice ((N : ℝ) - M - a) 0 with h | h <;> rw [h]
    · exact hMr
    · rw [mul_zero]; positivity
  have hX3 : X ≤ ε / 2 * N := le_trans (le_mul_of_one_le_left hX0 hE') hX2
  have hεN : ε * N ≤ N := mul_le_of_le_one_left hNp.le h1
  have hεl : ε * l ≤ l := mul_le_of_le_one_left hl.le h1
  have haf : (a : ℝ) + f ≤ (a + f) * E := le_mul_of_one_le_right (by linarith) hE'
  have hEl : l ≤ E * l := le_mul_of_one_le_left hl.le hE'
  have a1 : 0 ≤ (N : ℝ) - X - a - f := by linarith
  have hfr : (f : ℝ) ≤ M := by linarith
  have hfM : f ≤ M := by exact_mod_cast hfr
  refine ⟨hfM, ?_⟩
  -- the main inequality of the logarithms
  have key : (((E : ℝ) - ε) * N + (f + 1)) * l ≤ ((M : ℝ) - f) * Real.log S := by
    have a2 : 0 ≤ E * l - d := by linarith
    have a3 : ((N : ℝ) - X - a - f) * (E * l - d) ≤ ((M : ℝ) - f) * Real.log S := mul_le_mul (by linarith) hs a2 (by linarith)
    have a4 : 4 * (((a : ℝ) + f) * E + f + 1) * l ≤ ε * N * l := mul_le_mul_of_nonneg_right hN1 hl.le
    have a5 : 4 * d * N ≤ ε * l * N := mul_le_mul_of_nonneg_right hN2 hNp.le
    have a6 : 0 ≤ (X + a + f) * d := by positivity
    have a7 : (E : ℝ) * X * l ≤ ε / 2 * N * l := mul_le_mul_of_nonneg_right hX2 hl.le
    have e : ((N : ℝ) - X - a - f) * (E * l - d) = E * N * l - E * X * l - (a + f) * E * l - d * N + (X + a + f) * d := by ring
    rw [e] at a3
    linarith
  have e1 : (N : ℝ) ^ (((E : ℝ) - ε) * N) * (N : ℝ) ^ (f + 1) = Real.exp ((((E : ℝ) - ε) * N + (f + 1)) * l) := by
    rw [← Real.rpow_natCast (N : ℝ) (f + 1), ← Real.rpow_add hNp, Real.rpow_def_of_pos hNp, ← hl']
    congr 1; push_cast; ring
  have e2 : (S : ℝ) ^ (M - f) = Real.exp (((M : ℝ) - f) * Real.log S) := by
    rw [← Real.rpow_natCast (S : ℝ) (M - f), Real.rpow_def_of_pos hSp, Nat.cast_sub hfM]
    congr 1; ring
  rw [e1, e2]
  exact Real.exp_le_exp.mpr key

/-- (4), one N: the number K -/
theorem quot (b M S N f : ℕ) (x : ℝ) (hN : N = b + M) (hb : 1 ≤ b) (hN2 : 2 ≤ N) (hS1 : 1 ≤ S) (hf : f ≤ M) (hx : 1 ≤ x) (h : x * (N : ℝ) ^ (f + 1) ≤ (S : ℝ) ^ (M - f)) :
    x ≤ ((S ^ M / (b + M * S) ^ f : ℕ) : ℝ) := by
  have hX0 : 0 < b + M * S := by omega
  obtain ⟨K, hK⟩ : ∃ K, K = S ^ M / (b + M * S) ^ f := ⟨_, rfl⟩
  have h1 : S ^ M < (b + M * S) ^ f * (K + 1) := by rw [hK]; exact Nat.lt_mul_div_succ _ (Nat.pow_pos hX0)
  have h2 : b + M * S ≤ N * S := by
    have : b ≤ b * S := Nat.le_mul_of_pos_right _ hS1
    rw [hN, Nat.add_mul]; omega
  have h3 : S ^ f * S ^ (M - f) < S ^ f * (N ^ f * (K + 1)) := by
    calc S ^ f * S ^ (M - f) = S ^ M := by rw [← pow_add]; congr 1; omega
      _ < (b + M * S) ^ f * (K + 1) := h1
      _ ≤ (N * S) ^ f * (K + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 f)
      _ = S ^ f * (N ^ f * (K + 1)) := by rw [mul_pow]; ring
  have h4 : S ^ (M - f) < N ^ f * (K + 1) := lt_of_mul_lt_mul_left h3 (Nat.zero_le _)
  have h5 : (S : ℝ) ^ (M - f) < (N : ℝ) ^ f * (K + 1) := by exact_mod_cast h4
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have h6 : (0 : ℝ) < (N : ℝ) ^ f := by positivity
  have h7 : x * N < K + 1 := by
    refine lt_of_mul_lt_mul_left ?_ h6.le
    calc (N : ℝ) ^ f * (x * N) = x * (N : ℝ) ^ (f + 1) := by ring
      _ ≤ (S : ℝ) ^ (M - f) := h
      _ < _ := h5
  rw [← hK]
  nlinarith

end DAr
open DAr

/-- (N2) module PT4DimArith. Text, Section 7: from the finite form to the exponent D (k - 1). -/
theorem many_of_core (k D B a f C d : ℕ) (hk : 2 ≤ k) (hD : 1 ≤ D) (hB : 1 ≤ B) (hC : 1 ≤ C) (h : CoreP k D B a f C d) : Pyr.Many ((D : ℝ) * ((k : ℝ) - 1)) d := by
  intro ε hε
  obtain ⟨E, hE⟩ : ∃ E, E = D * (k - 1) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Nat.succ_le_of_lt (Nat.mul_pos hD (by omega))
  have hEr : (D : ℝ) * ((k : ℝ) - 1) = E := by rw [hE, Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  rw [hEr]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min ε 1 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min hε one_pos
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_right _ _
  have hδε : δ ≤ ε := by rw [hδ]; exact min_le_left _ _
  obtain ⟨A0, hA0⟩ := exists_nat_ge (2 * (B * E : ℝ) / δ)
  obtain ⟨A, hA⟩ : ∃ A, A = A0 + 1 := ⟨_, rfl⟩
  have hAB : 2 * (B * E : ℝ) ≤ δ * (A + B) := by
    rw [div_le_iff₀ hδ0] at hA0
    have h1 : (0 : ℝ) ≤ δ * (1 + B) := by positivity
    rw [hA]; push_cast; linarith
  obtain ⟨De, hDe⟩ : ∃ De, De = (2 * (A + B)) ^ E * ((9600 * k) ^ k * (2 * (A + B) + 1)) ^ D * (2 * C) := ⟨_, rfl⟩
  have hD1 : 1 ≤ De := by
    rw [hDe]
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)))) (by omega))
  obtain ⟨N1, hN1⟩ := exists_nat_ge (4 * (((a : ℝ) + f) * E + f + 1) / δ)
  obtain ⟨N2, hN2⟩ := exists_nat_ge (Real.exp (4 * Real.log De / δ))
  refine ⟨max (2 * (A + B) * (C * ((9600 * k) ^ k * (2 * (A + B) + 1)) + 200 + (D + 1).factorial + a + 1)) (max N1 N2), fun N hN => ?_⟩
  have g0 := le_trans (le_max_left _ _) hN
  have g1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have g2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have r1 : 4 * (((a : ℝ) + f) * E + f + 1) ≤ δ * (N : ℝ) := by
    have h : 4 * (((a : ℝ) + f) * E + f + 1) / δ ≤ (N : ℝ) := le_trans hN1 (by exact_mod_cast g1)
    rw [div_le_iff₀ hδ0] at h; linarith
  have r2 : 4 * Real.log De ≤ δ * Real.log N := by
    have h : Real.exp (4 * Real.log De / δ) ≤ (N : ℝ) := le_trans hN2 (by exact_mod_cast g2)
    have h' := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h)).mpr h
    rw [div_le_iff₀ hδ0] at h'; linarith
  obtain ⟨n, q, M, S, hp, hn, hfa, hq, hqn, hS, hMp, hNM, hAM, hS1, hS4⟩ := params k D B a C A N hk hD hB hC (by omega) g0
  rw [← hE, ← hDe] at hS4
  have hBn : 1 ≤ B * n := Nat.succ_le_of_lt (Nat.mul_pos hB (by omega))
  have hN2' : 2 ≤ N := by
    have := Nat.le_mul_of_pos_left n hB
    omega
  obtain ⟨hfM, hb⟩ := big E A B a f N M S De δ hδ0 hδ1 hE1 (by omega) hAB hAM hS4 hS1 hD1 hN2' r1 r2
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hE1r : (1 : ℝ) ≤ E := by exact_mod_cast hE1
  have hx : (1 : ℝ) ≤ (N : ℝ) ^ (((E : ℝ) - δ) * N) := Real.one_le_rpow hN1r (mul_nonneg (by linarith) (by linarith))
  have hKr := quot (B * n + a) M S N f _ hNM (by omega) hN2' hS1 hfM hx hb
  have : Fact n.Prime := ⟨hp⟩
  obtain ⟨v, hv, hv'⟩ := h hn hfa q M S (S ^ M / (B * n + a + M * S) ^ f) hq hqn hS hMp (Nat.div_mul_le_self _ _)
  subst hNM
  refine ⟨_, v, le_trans (Real.rpow_le_rpow_of_exponent_le hN1r ?_) hKr, hv, hv'⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end PT4.Dim

#print axioms PT4.Dim.many_of_core
