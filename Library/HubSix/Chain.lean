/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.HubSix.Frame

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. The number n is the length of the configuration. There are points: fifteen fixed points s_0, ..., s_14, and chain points A_k (2k <= n+1) and Z_k (2k <= n). There are forms: f_0, ..., f_20, L_k (k >= 1, 2k+2 <= n), M_k (k >= 3, 2k+1 <= n), one form Om, one form W if n is even, and one form U if n is odd. A fixed table (Inc) says which point is on which form. A realization (Real n x h) gives each point v a vector x(v) in R^5 and each form f a vector h(f) in R^5 such that h(f).x(v) >= 0 for all forms and points that are present, with equality exactly if v is on f in the table. The product is the standard scalar product.
For u, P in R^5 write u ~ P if u = c*P with a real number c > 0 (Pm).
The frame condition (Fr x) says: x(A_0) ~ (1,0,0,0,0), x(Z_0) ~ (1,1,0,0,0), x(A_1) ~ (1,1,0,1,0), x(Z_1) ~ (1,1,1,1,0), x(A_2) ~ (1,1,1,1,1); each vector orthogonal to x(s_2) and x(s_3) has its coordinates 1 and 2 equal to 0; each vector orthogonal to x(s_0) and x(s_1) has its coordinates 3 and 4 equal to 0. The coordinates are numbered 0, ..., 4.
All results assume a realization with n >= 6 and the frame condition.

The forms f_4 to f_7. The table puts s_0, s_1, s_2, s_3 on f_4 and not A_0. So all coordinates of h(f_4) except the first are 0, and the first is positive (Real.f4). The form f_5 contains s_0, s_1, A_0, Z_0 and not Z_1. So the coordinates 3 and 4 are 0, then the coordinate 0 is 0 by A_0 and the coordinate 1 is 0 by Z_0, and the coordinate 2 is positive by Z_1 (Real.f5). The form f_6 contains s_0, s_1, Z_0, Z_1 and not A_0. So the coordinates 3, 4 are 0, the coordinate 1 is minus the coordinate 0, the coordinate 2 is 0, and the coordinate 0 is positive (Real.f6). The form f_7 contains s_2, s_3, A_0, A_1 and not A_2. So the coordinates 1, 2, 0, 3 are 0 and the coordinate 4 is positive (Real.f7).

The points s_2, s_3 (Real.hubk). Such a point is on f_4 and f_7, not on f_5, and on f_12. So its coordinates 0 and 4 are 0 and its coordinate 2 is positive. The form f_12 contains s_2, s_3 and A_0 and not A_1, so h(f_12) = (0, 0, 0, p, r) with p > 0. Hence the coordinate 3 of the point is 0. Dividing by the coordinate 2 gives (0, -kappa, 1, 0, 0).
The points s_0, s_1 (Real.hubh). Such a point is on f_4, f_5, f_6 and not on f_7. So its coordinates 0, 2, 1 are 0 and its coordinate 4 is positive. Dividing by the coordinate 4 gives (0, 0, 0, -eta, 1).

The chain (Real.chain). A tool (Real.plane): if three points with independent vectors and a fourth point v lie on two forms whose vectors are independent, then x(v) is in the span of the three. All linear independences come from triangular patterns in the table (Real.iv3).
(a) All A_k are on f_0 and f_1, so x(A_k) is in the span of x(A_0), x(A_1), x(A_2). By the frame its coordinates 3, 4 are equal to its coordinates 1, 2.
(b) A_k, Z_k, s_2, s_3 lie on two common forms: f_7 and f_12 for k = 0, f_7 and f_8 for k = 1, f_10 and f_9 for k = 2, f_10 and M_3 for k = 3 (f_10 and W if n = 6), and M_{k-1} and M_k for k >= 4 (M_{k-1} and W if 2k = n). The vectors of s_2 and s_3 have the coordinates 0, 3, 4 equal to 0. So the coordinates 0, 3, 4 of x(Z_k) are proportional to those of x(A_k).
(c) Z_k, A_{k+1}, s_0, s_1 lie on two common forms: f_5 and f_6 for k = 0, f_6 and L_1 for k = 1, and L_{k-1} and L_k for k >= 2 (L_{k-1} and U if 2k+1 = n). The vectors of s_0 and s_1 have the coordinates 0, 1, 2 equal to 0. So the coordinates 0, 1, 2 of x(A_{k+1}) are proportional to those of x(Z_k).
The coordinate 0 of each chain vector is positive, since no chain point is on f_4.
(d) Define D and T by x(Z_2) ~ (1, 1-D, 1+T, 1, 1); the last two entries are 1 by (b) and x(A_2) ~ (1,1,1,1,1). All Z_k are on f_2 and f_3, so x(Z_k) is in the span of x(Z_0), x(Z_1), x(Z_2). On these three vectors two equations hold: coordinate 1 = coordinate 0 - D*(coordinate 4), and coordinate 2 = coordinate 3 + T*(coordinate 4). So they hold for all Z_k.
(e) Let s_0' = (0,0) and s_{k+1}' = (1 - D*s_k2', s_k1' + T*s_k2'). Induction on k: x(A_0) ~ (1, 0, 0, 0, 0). If x(A_k) ~ (1, s_k', s_k'), then by (b) x(Z_k) has the coordinates 3, 4 equal to s_k' after division by the coordinate 0, and by (d) the coordinates 1, 2 are s_{k+1}'. If x(Z_k) ~ (1, s_{k+1}', s_k'), then by (c) x(A_{k+1}) has the coordinates 1, 2 equal to s_{k+1}', and by (a) also the coordinates 3, 4.

=== STATEMENTS
* Real.f4 : Let n >= 6, let (x, h) be a realization of the table of length n in R^5, and let the frame condition hold for x. Then h(f_4) is a positive real multiple of (1,0,0,0,0).
  Reader verdict: FAITHFUL
* Real.f5 : Let n >= 6, let (x, h) be a realization of the table of length n in R^5, and let the frame condition hold for x. Then h(f_5) is a positive real multiple of (0,0,1,0,0).
  Reader verdict: FAITHFUL
* Real.f6 : Let n >= 6, let (x, h) be a realization of the table of length n in R^5, and let the frame condition hold for x. Then h(f_6) is a positive real multiple of (1,-1,0,0,0).
  Reader verdict: FAITHFUL
* Real.f7 : Let n >= 6, let (x, h) be a realization of the table of length n in R^5, and let the frame condition hold for x. Then h(f_7) is a positive real multiple of (0,0,0,0,1).
  Reader verdict: FAITHFUL
* Real.hubk : Let n >= 6, let (x, h) be a realization of the table of length n in R^5, let the frame condition hold for x, and let i = 2 or i = 3. Then there is a real number kappa such that x(s_i) is a positive real multiple of (0,-kappa,1,0,0). (kappa can depend on i, and its sign is not stated.)
  Reader verdict: FAITHFUL
* Real.hubh : Let n >= 6, let (x, h) be a realization of the table of length n in R^5, let the frame condition hold for x, and let i = 0 or i = 1. Then there is a real number eta such that x(s_i) is a positive real multiple of (0,0,0,-eta,1). (eta can depend on i, and its sign is not stated.)
  Reader verdict: FAITHFUL
* Real.chain : Let n >= 6, let (x, h) be a realization of the table of length n in R^5, and let the frame condition hold for x. Then there are real numbers T and D such that x(A_k) is a positive real multiple of (1, a_k, b_k, a_k, b_k) for every natural k with 2k <= n+1, and x(Z_k) is a positive real multiple of (1, a_{k+1}, b_{k+1}, a_k, b_k) for every natural k with 2k <= n, where (a_0, b_0) = (0, 0) and (a_{k+1}, b_{k+1}) = (1 - D*b_k, a_k + T*b_k). No sign condition on T and D is stated.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4
namespace HubS
open HubN

section
variable {n : ℕ} {x : V → E5} {h : F → E5}

/-- the forms 4, 5, 6, 7 -/
theorem Real.f4 (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) : Pm (h (.f 4)) ![1, 0, 0, 0, 0] := by
  obtain ⟨a1, a2⟩ := B.lk _ (R.z (.f 4) (.s 2) (by ok) (by ok) rfl) (R.z (.f 4) (.s 3) (by ok) (by ok) rfl)
  obtain ⟨a3, a4⟩ := B.lh _ (R.z (.f 4) (.s 0) (by ok) (by ok) rfl) (R.z (.f 4) (.s 1) (by ok) (by ok) rfl)
  have p := B.A0.pos (R.p (.f 4) (.A 0) (by ok) (by ok) rfl)
  rw [dot5c'] at p
  exact ⟨h (.f 4) 0, by linarith, ext5 (by simp) (by simp [a1]) (by simp [a2]) (by simp [a3]) (by simp [a4])⟩

theorem Real.f5 (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) : Pm (h (.f 5)) ![0, 0, 1, 0, 0] := by
  obtain ⟨a3, a4⟩ := B.lh _ (R.z (.f 5) (.s 0) (by ok) (by ok) rfl) (R.z (.f 5) (.s 1) (by ok) (by ok) rfl)
  have z0 := B.A0.zero (R.z (.f 5) (.A 0) (by ok) (by ok) rfl)
  have z1 := B.Z0.zero (R.z (.f 5) (.Z 0) (by ok) (by ok) rfl)
  have p := B.Z1.pos (R.p (.f 5) (.Z 1) (by ok) (by ok) rfl)
  rw [dot5c'] at p z0 z1
  exact ⟨h (.f 5) 2, by linarith, ext5 (by simp; linarith) (by simp; linarith) (by simp) (by simp [a3]) (by simp [a4])⟩

theorem Real.f6 (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) : Pm (h (.f 6)) ![1, -1, 0, 0, 0] := by
  obtain ⟨a3, a4⟩ := B.lh _ (R.z (.f 6) (.s 0) (by ok) (by ok) rfl) (R.z (.f 6) (.s 1) (by ok) (by ok) rfl)
  have z0 := B.Z0.zero (R.z (.f 6) (.Z 0) (by ok) (by ok) rfl)
  have z1 := B.Z1.zero (R.z (.f 6) (.Z 1) (by ok) (by ok) rfl)
  have p := B.A0.pos (R.p (.f 6) (.A 0) (by ok) (by ok) rfl)
  rw [dot5c'] at p z0 z1
  exact ⟨h (.f 6) 0, by linarith, ext5 (by simp) (by simp; linarith) (by simp; linarith) (by simp [a3]) (by simp [a4])⟩

theorem Real.f7 (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) : Pm (h (.f 7)) ![0, 0, 0, 0, 1] := by
  obtain ⟨a1, a2⟩ := B.lk _ (R.z (.f 7) (.s 2) (by ok) (by ok) rfl) (R.z (.f 7) (.s 3) (by ok) (by ok) rfl)
  have z0 := B.A0.zero (R.z (.f 7) (.A 0) (by ok) (by ok) rfl)
  have z1 := B.A1.zero (R.z (.f 7) (.A 1) (by ok) (by ok) rfl)
  have p := B.A2.pos (R.p (.f 7) (.A 2) (by ok) (by ok) rfl)
  rw [dot5c'] at p z0 z1
  exact ⟨h (.f 7) 4, by linarith, ext5 (by simp; linarith) (by simp [a1]) (by simp [a2]) (by simp; linarith) (by simp)⟩

/-- a hub of l' -/
theorem Real.hubk (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) (i : ℕ) (hi : i = 2 ∨ i = 3) : ∃ κ : ℝ, Pm (x (.s i)) ![0, -κ, 1, 0, 0] := by
  obtain ⟨a1, a2⟩ := B.lk _ (R.z (.f 12) (.s 2) (by ok) (by ok) rfl) (R.z (.f 12) (.s 3) (by ok) (by ok) rfl)
  have z0 := B.A0.zero (R.z (.f 12) (.A 0) (by ok) (by ok) rfl)
  have p3 := B.A1.pos (R.p (.f 12) (.A 1) (by ok) (by ok) rfl)
  have o : Ok n (.s i) := by rcases hi with rfl | rfl <;> ok
  have e4 : x (.s i) ⬝ᵥ h (.f 4) = 0 := by
    rw [dotProduct_comm]; exact R.z (.f 4) (.s i) (by ok) o (by rcases hi with rfl | rfl <;> rfl)
  have e7 : x (.s i) ⬝ᵥ h (.f 7) = 0 := by
    rw [dotProduct_comm]; exact R.z (.f 7) (.s i) (by ok) o (by rcases hi with rfl | rfl <;> rfl)
  have e12 := R.z (.f 12) (.s i) (by ok) o (by rcases hi with rfl | rfl <;> rfl)
  have e5 : 0 < x (.s i) ⬝ᵥ h (.f 5) := by
    rw [dotProduct_comm]; exact R.p (.f 5) (.s i) (by ok) o (by rcases hi with rfl | rfl <;> rfl)
  have u0 := (R.f4 hn B).zero e4
  have u4 := (R.f7 hn B).zero e7
  have u2 := (R.f5 hn B).pos e5
  rw [dot5c'] at u0 u4 u2 z0 p3
  rw [Z.dot5] at e12
  have c0 : h (.f 12) 0 = 0 := by linarith
  have v0 : x (.s i) 0 = 0 := by linarith
  have v4 : x (.s i) 4 = 0 := by linarith
  have v2 : 0 < x (.s i) 2 := by linarith
  have v3 : x (.s i) 3 = 0 := by
    have p : 0 < h (.f 12) 3 := by rw [c0, a1, a2] at p3; linarith
    rw [c0, a1, a2, v4] at e12
    have : h (.f 12) 3 * x (.s i) 3 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left p.ne'
  refine ⟨-(x (.s i) 1) / x (.s i) 2, x (.s i) 2, v2, ext5 (by simp [v0]) ?_ (by simp) (by simp [v3]) (by simp [v4])⟩
  simp; field_simp

/-- a hub of l -/
theorem Real.hubh (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) (i : ℕ) (hi : i = 0 ∨ i = 1) : ∃ η : ℝ, Pm (x (.s i)) ![0, 0, 0, -η, 1] := by
  have o : Ok n (.s i) := by rcases hi with rfl | rfl <;> ok
  have e4 : x (.s i) ⬝ᵥ h (.f 4) = 0 := by
    rw [dotProduct_comm]; exact R.z (.f 4) (.s i) (by ok) o (by rcases hi with rfl | rfl <;> rfl)
  have e5 : x (.s i) ⬝ᵥ h (.f 5) = 0 := by
    rw [dotProduct_comm]; exact R.z (.f 5) (.s i) (by ok) o (by rcases hi with rfl | rfl <;> rfl)
  have e6 : x (.s i) ⬝ᵥ h (.f 6) = 0 := by
    rw [dotProduct_comm]; exact R.z (.f 6) (.s i) (by ok) o (by rcases hi with rfl | rfl <;> rfl)
  have e7 : 0 < x (.s i) ⬝ᵥ h (.f 7) := by
    rw [dotProduct_comm]; exact R.p (.f 7) (.s i) (by ok) o (by rcases hi with rfl | rfl <;> rfl)
  have u0 := (R.f4 hn B).zero e4
  have u2 := (R.f5 hn B).zero e5
  have u1 := (R.f6 hn B).zero e6
  have u4 := (R.f7 hn B).pos e7
  rw [dot5c'] at u0 u1 u2 u4
  have v4 : 0 < x (.s i) 4 := by linarith
  refine ⟨-(x (.s i) 3) / x (.s i) 4, x (.s i) 4, v4, ext5 (by simp; linarith) (by simp; linarith) (by simp; linarith) ?_ (by simp)⟩
  simp; field_simp

/-- all chain points -/
theorem Real.chain (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) : ∃ T D : ℝ, (∀ k, 2 * k ≤ n + 1 → Pm (x (.A k)) (PA T D k)) ∧ (∀ k, 2 * k ≤ n → Pm (x (.Z k)) (PZ T D k)) := by
  -- the points A_k are in the plane of A_0, A_1, A_2
  have iA := R.iv3 (.A 2) (.A 1) (.A 0) (.f 7) (.f 12) (.f 4) (by ok) (by ok) rfl
  have pA : ∀ C : E5, C ⬝ᵥ x (.A 0) = 0 → C ⬝ᵥ x (.A 1) = 0 → C ⬝ᵥ x (.A 2) = 0 → ∀ k, 2 * k ≤ n + 1 → C ⬝ᵥ x (.A k) = 0 := by
    intro C c0 c1 c2 k hk
    exact R.plane (v := .A k) (w := .s 10) (w' := .s 0) (f := .f 1) (g := .f 0) iA ⟨by simpa [Ok] using hk, by ok, by ok, by ok⟩ (by ok) (by ok)
      rfl rfl c2 c1 c0
  have a13 : ∀ k, 2 * k ≤ n + 1 → x (.A k) 3 = x (.A k) 1 ∧ x (.A k) 4 = x (.A k) 2 := by
    intro k hk
    have h1 := pA ![0, 1, 0, -1, 0] (B.A0.zero' (by simp [Z.dot5])) (B.A1.zero' (by simp [Z.dot5])) (B.A2.zero' (by simp [Z.dot5])) k hk
    have h2 := pA ![0, 0, 1, 0, -1] (B.A0.zero' (by simp [Z.dot5])) (B.A1.zero' (by simp [Z.dot5])) (B.A2.zero' (by simp [Z.dot5])) k hk
    rw [dot5c] at h1 h2
    constructor <;> linarith
  -- heights
  have p0 : ∀ v, Ok n v → Inc n (.f 4) v = false → 0 < x v 0 := by
    intro v hv i
    have h1 := R.p (.f 4) v (by ok) hv i
    obtain ⟨c, hc, e⟩ := R.f4 hn B
    rw [e, smul_dotProduct, dot5c, smul_eq_mul] at h1
    have := Z.pr h1 hc
    linarith
  -- from A_k to Z_k : coordinates 3, 4 stay
  have stepZ : ∀ k, 2 * k ≤ n → x (.Z k) 3 * x (.A k) 0 = x (.A k) 3 * x (.Z k) 0 ∧ x (.Z k) 4 * x (.A k) 0 = x (.A k) 4 * x (.Z k) 0 := by
    intro k hk
    have oA : Ok n (.A k) := by show 2 * k ≤ n + 1; omega
    have oZ : Ok n (.Z k) := hk
    have li := R.iv3 (.A k) (.s 2) (.s 3) (.f 4) (.f 19) (.f 11) ⟨oA, by ok, by ok⟩ (by ok) (by rfl)
    obtain ⟨κ1, k1⟩ := R.hubk hn B 2 (Or.inl rfl)
    obtain ⟨κ2, k2⟩ := R.hubk hn B 3 (Or.inr rfl)
    have key : ∀ C : E5, C ⬝ᵥ x (.A k) = 0 → C ⬝ᵥ x (.s 2) = 0 → C ⬝ᵥ x (.s 3) = 0 → C ⬝ᵥ x (.Z k) = 0 := by
      intro C c0 c1 c2
      rcases Nat.lt_or_ge k 4 with h4 | h4
      · interval_cases k
        · exact R.plane (v := .Z 0) (w := .A 1) (w' := .s 0) (f := .f 7) (g := .f 12) li (by ok) (by ok) (by ok) rfl rfl c0 c1 c2
        · exact R.plane (v := .Z 1) (w := .A 0) (w' := .s 0) (f := .f 7) (g := .f 8) li (by ok) (by ok) (by ok) rfl rfl c0 c1 c2
        · exact R.plane (v := .Z 2) (w := .A 3) (w' := .s 0) (f := .f 10) (g := .f 9) li (by ok) (by ok) (by ok) rfl rfl c0 c1 c2
        · rcases Nat.lt_or_ge 6 n with h5 | h5
          · exact R.plane (v := .Z 3) (w := .A 2) (w' := .s 0) (f := .f 10) (g := .M 3) li (by ok) (by ok) (by ok) rfl rfl c0 c1 c2
          · obtain rfl : n = 6 := by omega
            exact R.plane (v := .Z 3) (w := .A 2) (w' := .s 0) (f := .f 10) (g := .W) li (by ok) (by ok) (by ok) rfl rfl c0 c1 c2
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rcases Nat.lt_or_ge (2 * (m + 1)) n with h5 | h5
        · exact R.plane (v := .Z (m + 1)) (w := .A m) (w' := .s 0) (f := .M m) (g := .M (m + 1)) li (by ok) (by ok) (by ok) (by pat6) (by pat6)
            c0 c1 c2
        · have : 2 * (m + 1) = n := by omega
          exact R.plane (v := .Z (m + 1)) (w := .A m) (w' := .s 0) (f := .M m) (g := .W) li (by ok) (by ok) (by ok) (by pat6) (by pat6) c0 c1 c2
    have h1 := key ![-(x (.A k) 3), 0, 0, x (.A k) 0, 0] (by rw [dot5c]; ring) (k1.zero' (by simp [Z.dot5])) (k2.zero' (by simp [Z.dot5]))
    have h2 := key ![-(x (.A k) 4), 0, 0, 0, x (.A k) 0] (by rw [dot5c]; ring) (k1.zero' (by simp [Z.dot5])) (k2.zero' (by simp [Z.dot5]))
    rw [dot5c] at h1 h2
    constructor <;> linarith
  -- from Z_k to A_(k+1) : coordinates 1, 2 stay
  have stepA : ∀ k, 2 * (k + 1) ≤ n + 1 → x (.A (k + 1)) 1 * x (.Z k) 0 = x (.Z k) 1 * x (.A (k + 1)) 0 ∧ x (.A (k + 1)) 2 * x (.Z k) 0 = x (.Z k) 2 * x (.A (k + 1)) 0 := by
    intro k hk
    have oA : Ok n (.A (k + 1)) := hk
    have oZ : Ok n (.Z k) := by show 2 * k ≤ n; omega
    have li := R.iv3 (.Z k) (.s 0) (.s 1) (.f 4) (.f 2) (.f 0) ⟨oZ, by ok, by ok⟩ (by ok) (by rfl)
    obtain ⟨η1, k1⟩ := R.hubh hn B 0 (Or.inl rfl)
    obtain ⟨η2, k2⟩ := R.hubh hn B 1 (Or.inr rfl)
    have key : ∀ C : E5, C ⬝ᵥ x (.Z k) = 0 → C ⬝ᵥ x (.s 0) = 0 → C ⬝ᵥ x (.s 1) = 0 → C ⬝ᵥ x (.A (k + 1)) = 0 := by
      intro C c0 c1 c2
      rcases Nat.lt_or_ge k 2 with h4 | h4
      · interval_cases k
        · exact R.plane (v := .A 1) (w := .A 0) (w' := .Z 1) (f := .f 5) (g := .f 6) li (by ok) (by ok) (by ok) rfl rfl c0 c1 c2
        · exact R.plane (v := .A 2) (w := .Z 0) (w' := .A 0) (f := .f 6) (g := .L 1) li (by ok) (by ok) (by ok) rfl rfl c0 c1 c2
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rcases Nat.lt_or_ge (2 * (m + 1) + 1) n with h5 | h5
        · exact R.plane (v := .A (m + 1 + 1)) (w := .Z m) (w' := .s 2) (f := .L m) (g := .L (m + 1)) li (by ok) (by ok) (by ok) (by pat6) (by pat6)
            c0 c1 c2
        · have : 2 * (m + 1) + 1 = n := by omega
          exact R.plane (v := .A (m + 1 + 1)) (w := .Z m) (w' := .s 2) (f := .L m) (g := .U) li (by ok) (by ok) (by ok) (by pat6) (by pat6) c0 c1 c2
    have h1 := key ![-(x (.Z k) 1), x (.Z k) 0, 0, 0, 0] (by rw [dot5c]; ring) (k1.zero' (by simp [Z.dot5])) (k2.zero' (by simp [Z.dot5]))
    have h2 := key ![-(x (.Z k) 2), 0, x (.Z k) 0, 0, 0] (by rw [dot5c]; ring) (k1.zero' (by simp [Z.dot5])) (k2.zero' (by simp [Z.dot5]))
    rw [dot5c] at h1 h2
    constructor <;> linarith
  -- T and D from Z_2
  have z2 := p0 (.Z 2) (by ok) rfl
  let D : ℝ := 1 - x (.Z 2) 1 / x (.Z 2) 0
  let T : ℝ := x (.Z 2) 2 / x (.Z 2) 0 - 1
  have a2 : Pm (x (.A 2)) ![1, 1, 1, 1, 1] := B.A2
  have eZ2 : Pm (x (.Z 2)) ![1, 1 - D, 1 + T, 1, 1] := by
    obtain ⟨c, hc, e⟩ := a2
    obtain ⟨s1, s2⟩ := stepZ 2 (by omega)
    have q0 : x (.A 2) 0 = c := by rw [e]; simp
    have q3 : x (.A 2) 3 = c := by rw [e]; simp
    have q4 : x (.A 2) 4 = c := by rw [e]; simp
    rw [q0, q3] at s1
    rw [q0, q4] at s2
    refine ⟨x (.Z 2) 0, z2, ext5 (by simp) ?_ ?_ ?_ ?_⟩
    · simp [D]; field_simp
    · simp [T]; field_simp
    · simp; exact mul_right_cancel₀ hc.ne' (by linarith)
    · simp; exact mul_right_cancel₀ hc.ne' (by linarith)
  have iZ := R.iv3 (.Z 2) (.Z 1) (.Z 0) (.f 6) (.f 5) (.f 4) (by ok) (by ok) rfl
  have pZ : ∀ k, 2 * k ≤ n → x (.Z k) 1 = x (.Z k) 0 - D * x (.Z k) 4 ∧ x (.Z k) 2 = x (.Z k) 3 + T * x (.Z k) 4 := by
    intro k hk
    have key : ∀ C : E5, C ⬝ᵥ x (.Z 0) = 0 → C ⬝ᵥ x (.Z 1) = 0 → C ⬝ᵥ x (.Z 2) = 0 → C ⬝ᵥ x (.Z k) = 0 := by
      intro C c0 c1 c2
      exact R.plane (v := .Z k) (w := .s 1) (w' := .s 0) (f := .f 2) (g := .f 3) iZ ⟨by simpa [Ok] using hk, by ok, by ok, by ok⟩ (by ok) (by ok)
        rfl rfl c2 c1 c0
    have h1 := key ![1, -1, 0, 0, -D] (B.Z0.zero' (by simp [Z.dot5])) (B.Z1.zero' (by simp [Z.dot5])) (eZ2.zero' (by simp [Z.dot5]; try ring))
    have h2 := key ![0, 0, 1, -1, -T] (B.Z0.zero' (by simp [Z.dot5])) (B.Z1.zero' (by simp [Z.dot5])) (eZ2.zero' (by simp [Z.dot5]; try ring))
    rw [dot5c] at h1 h2
    constructor <;> linarith
  refine ⟨T, D, ?_⟩
  -- induction
  have AtoZ : ∀ k, 2 * k ≤ n → Pm (x (.A k)) (PA T D k) → Pm (x (.Z k)) (PZ T D k) := by
    intro k hk ⟨c, hc, e⟩
    obtain ⟨s1, s2⟩ := stepZ k hk
    obtain ⟨r1, r2⟩ := pZ k hk
    have hz := p0 (.Z k) hk rfl
    have q0 : x (.A k) 0 = c := by rw [e]; simp [PA]
    have q3 : x (.A k) 3 = c * (sg T D k).1 := by rw [e]; simp [PA]
    have q4 : x (.A k) 4 = c * (sg T D k).2 := by rw [e]; simp [PA]
    rw [q0, q3] at s1
    rw [q0, q4] at s2
    have t3 : x (.Z k) 3 = x (.Z k) 0 * (sg T D k).1 := mul_right_cancel₀ hc.ne' (by linarith)
    have t4 : x (.Z k) 4 = x (.Z k) 0 * (sg T D k).2 := mul_right_cancel₀ hc.ne' (by linarith)
    refine ⟨x (.Z k) 0, hz, ext5 (by simp [PZ]) ?_ ?_ (by simp [PZ, t3]) (by simp [PZ, t4])⟩
    · simp [PZ, sg]; rw [r1, t4]; ring
    · simp [PZ, sg]; rw [r2, t3, t4]; ring
  have ZtoA : ∀ k, 2 * (k + 1) ≤ n + 1 → Pm (x (.Z k)) (PZ T D k) → Pm (x (.A (k + 1))) (PA T D (k + 1)) := by
    intro k hk ⟨c, hc, e⟩
    obtain ⟨s1, s2⟩ := stepA k hk
    obtain ⟨r1, r2⟩ := a13 (k + 1) hk
    have hz := p0 (.A (k + 1)) hk rfl
    have q0 : x (.Z k) 0 = c := by rw [e]; simp [PZ]
    have q1 : x (.Z k) 1 = c * (sg T D (k + 1)).1 := by rw [e]; simp [PZ]
    have q2 : x (.Z k) 2 = c * (sg T D (k + 1)).2 := by rw [e]; simp [PZ]
    rw [q0, q1] at s1
    rw [q0, q2] at s2
    have t1 : x (.A (k + 1)) 1 = x (.A (k + 1)) 0 * (sg T D (k + 1)).1 := mul_right_cancel₀ hc.ne' (by linarith)
    have t2 : x (.A (k + 1)) 2 = x (.A (k + 1)) 0 * (sg T D (k + 1)).2 := mul_right_cancel₀ hc.ne' (by linarith)
    exact ⟨x (.A (k + 1)) 0, hz, ext5 (by simp [PA]) (by simp [PA, t1]) (by simp [PA, t2]) (by simp [PA, r1, t1]) (by simp [PA, r2, t2])⟩
  have allA : ∀ k, 2 * k ≤ n + 1 → Pm (x (.A k)) (PA T D k) := by
    intro k
    induction k with
    | zero => intro _; have := B.A0; simpa [PA, sg] using this
    | succ k ih => intro hk; exact ZtoA k hk (AtoZ k (by omega) (ih (by omega)))
  exact ⟨allA, fun k hk => AtoZ k hk (allA k (by omega))⟩
end

end HubS
end PT4
