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
Section 12, statement (12.7): the vertices `v_t`, `u_r` on a facet of `P(a,b)`, from the point `q = (y,y')` of the facet.

HAND PROOF. Let `c_i` be the values of `ψ` at `1, x, x², z, z²`. Then `ψ(v_0) + ψ(v_{N-1}) + 2ψ(v_N) = N(N-1)c_0`, so `c_0 ≥ 0`. If `c_0 = 0`, then all three values are 0, so `c_1 = c_2 = 0`, and
in the same way `c_3 = c_4 = 0`, so `ψ = 0`. So `c_0 > 0`, and `q = (c_1, c_2, c_3, c_4)/c_0`. In the plane, let all `ṽ_t(y)` be nonnegative. If `ṽ_t(y) = 0`, then the inequalities of the two
neighbours of `t` show that `y` is on the side of the polygon `𝒜` with the number `t`. So `y` is a vertex or inside this side. At the vertex `(k,k²)` we have `ṽ_t = (k-t)(k-t-1)`, `ṽ_N = k(N-k)`, and exactly
two of them are 0. Inside a side, each other `ṽ_s` is a sum of two nonnegative numbers that are not both 0, so exactly one is 0.

FIDELITY. Printed: "the facet $\Phi$ contains two of the vertices $v_t$ if $y$ is a vertex of $\mathcal A$, one if $y$ is inside a side of $\mathcal A$, and none if not. The same holds for $y'$, $\mathcal B$ and
the vertices $u_r$." Before it: "Each linear form $\psi$ on $\cF$ with $\psi(1)=1$ is the value $F\mapsto\tilde F(q)$ at a unique point $q$ ... So $\psi(1)\ge0$. If $\psi(1)=0$ ... $\psi=0$, which is false."
Lean (`facet_points`): `N, M ≥ 2`; `ψ` is a linear form, not 0, on the functions `e_0 + e_1 x + e_2 x² + e_3 z + e_4 z²`, nonnegative at the functions `v_t = (x-t)(x-t-1)` (`t < N`), `v_N = x(N-x)` and
at the functions `u_r`. Then `ψ(1) > 0`, there is exactly one point `q` with `ψ(F) = ψ(1) F̃(q)`, and the number of the `t ≤ N` with `ψ(v_t) = 0` is 2, 1 or 0 in the three printed cases; the same for `u_r`.
The form of a facet of `P(a,b)` is such a form by Lemma 8.1, and it is 0 at exactly the vertices on the facet; this link is in `facet_vertices` in `FacetVertices.lean`.

Fidelity (verdict of a reader who did not write the file): `facet_points` STRONGER: the counts 2, 1, 0 as printed, for every non-zero form that is nonnegative at all `v_t`, `u_r`, so for each facet form. The
step from a facet of `P(a,b)` to its form is not in the statement.
-/

namespace UniquePolytopes.Text
open Module

/-- `ṽ_t(y)` for `v_t = (x-t)(x-t-1)`, `t < N`, and `v_N = x(N-x)` -/
def tl (N t : ℕ) (y : ℝ × ℝ) : ℝ := if t < N then y.2 - (2 * t + 1) * y.1 + t * (t + 1) else N * y.1 - y.2

/-- the vertices `(k,k²)` of the polygon `𝒜` -/
def IsVert (N : ℕ) (y : ℝ × ℝ) : Prop := ∃ k : ℕ, k ≤ N ∧ y = ((k : ℝ), (k : ℝ) ^ 2)

/-- `y` is inside the side of `𝒜` between two consecutive vertices -/
def InsideSide (N : ℕ) (y : ℝ × ℝ) : Prop :=
  (∃ k : ℕ, k < N ∧ y ∈ openSegment ℝ ((k : ℝ), (k : ℝ) ^ 2) (((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ 2)) ∨ y ∈ openSegment ℝ ((0 : ℝ), (0 : ℝ)) ((N : ℝ), (N : ℝ) ^ 2)

theorem seg_iff {a b u w : ℝ} (hab : a < b) (y : ℝ × ℝ) : y ∈ openSegment ℝ (a, u) (b, w) ↔ a < y.1 ∧ y.1 < b ∧ (b - a) * y.2 = (b - y.1) * u + (y.1 - a) * w := by
  constructor
  · rintro ⟨s, r, hs, hr, h, rfl⟩
    obtain rfl : s = 1 - r := by linarith
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by ring⟩
  · rintro ⟨h1, h2, h3⟩
    have hd : 0 < b - a := by linarith
    refine ⟨(b - y.1) / (b - a), (y.1 - a) / (b - a), div_pos (by linarith) hd, div_pos (by linarith) hd, by field_simp; ring, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; field_simp; ring
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; field_simp; linarith

/-- the count in one plane -/
theorem plane_count {N : ℕ} (hN : 2 ≤ N) (y : ℝ × ℝ) (h : ∀ t ≤ N, 0 ≤ tl N t y) :
    (IsVert N y → {t | t ≤ N ∧ tl N t y = 0}.ncard = 2) ∧ (InsideSide N y → {t | t ≤ N ∧ tl N t y = 0}.ncard = 1) ∧
    (¬ IsVert N y → ¬ InsideSide N y → {t | t ≤ N ∧ tl N t y = 0} = ∅) := by
  obtain ⟨p, q⟩ := y
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have e1 : ∀ t, t < N → tl N t (p, q) = q - (2 * t + 1) * p + t * (t + 1) := fun t ht => ite_eq_left ht
  have e2 : tl N N (p, q) = N * p - q := ite_eq_right (lt_irrefl N)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, hk, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
    have z : ∀ t, t < N → (tl N t ((k : ℝ), (k : ℝ) ^ 2) = 0 ↔ k = t ∨ k = t + 1) := fun t ht => by
      rw [e1 t ht, show (k : ℝ) ^ 2 - (2 * t + 1) * k + t * (t + 1) = (k - t) * (k - (t + 1)) by ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]
      norm_cast
    have z' : tl N N ((k : ℝ), (k : ℝ) ^ 2) = 0 ↔ k = 0 ∨ k = N := by
      rw [e2, show (N : ℝ) * k - k ^ 2 = k * (N - k) by ring, mul_eq_zero, sub_eq_zero]
      norm_cast; rw [eq_comm (a := N)]
    have : {t | t ≤ N ∧ tl N t ((k : ℝ), (k : ℝ) ^ 2) = 0} = {k, if k = 0 then N else k - 1} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases Nat.lt_or_ge t N with ht | ht
      · rw [z t ht]; split_ifs <;> omega
      · constructor
        · rintro ⟨h1, h2⟩
          obtain rfl : t = N := by omega
          rw [z'] at h2; split_ifs <;> omega
        · intro h1
          have : t = N := by split_ifs at h1 <;> omega
          subst this
          refine ⟨le_rfl, z'.2 ?_⟩
          split_ifs at h1 <;> omega
    rw [this, Set.ncard_pair (by split_ifs <;> omega)]
  · intro hs
    obtain ⟨t, ht, h0, ho⟩ : ∃ t, t ≤ N ∧ tl N t (p, q) = 0 ∧ ∀ s, s ≤ N → s ≠ t → tl N s (p, q) ≠ 0 := by
      rcases hs with ⟨k, hk, hs⟩ | hs
      · rw [seg_iff (by push_cast; linarith)] at hs
        obtain ⟨h1, h2, h3⟩ := hs
        push_cast at h1 h2 h3
        have hq : q = (2 * k + 1) * p - k * (k + 1) := by linarith
        have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
        refine ⟨k, hk.le, by rw [e1 k hk, hq]; ring, fun s hs hne h0 => ?_⟩
        rcases Nat.lt_or_ge s N with hs' | hs'
        · rw [e1 s hs', hq] at h0
          have h5 : ((s : ℝ) - k) * (s + k + 1 - 2 * p) = 0 := by linarith
          rcases mul_eq_zero.1 h5 with h6 | h6
          · exact hne (by exact_mod_cast sub_eq_zero.1 h6)
          · rcases Nat.lt_or_gt_of_ne hne with h7 | h7
            · have : (s : ℝ) + 1 ≤ k := by exact_mod_cast h7
              linarith
            · have : (k : ℝ) + 1 ≤ s := by exact_mod_cast h7
              linarith
        · obtain rfl : s = N := by omega
          rw [e2, hq] at h0
          have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have a1 : (k + 1 - p) * (k * (s - k)) + (p - k) * ((k + 1) * (s - k - 1)) = 0 := by linarith
          have a2 : 0 ≤ (k + 1 - p) * (k * (s - k)) := mul_nonneg (by linarith) (mul_nonneg k0 (by linarith))
          have a3 : 0 ≤ (p - k) * ((k + 1) * (s - k - 1)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
          have a4 : (p - k) * ((k + 1) * (s - k - 1)) = 0 := by linarith
          have a5 : (k + 1 - p) * (k * (s - k)) = 0 := by linarith
          have a6 := (mul_eq_zero.1 ((mul_eq_zero.1 a4).resolve_left (by linarith))).resolve_left (by linarith)
          have a7 := (mul_eq_zero.1 ((mul_eq_zero.1 a5).resolve_left (by linarith))).resolve_right (by linarith)
          linarith
      · rw [seg_iff (by linarith)] at hs
        obtain ⟨h1, h2, h3⟩ := hs
        simp only at h1 h2 h3
        have hq : q = N * p := by
          have : (N : ℝ) * q = N * (N * p) := by linarith
          exact mul_left_cancel₀ (by linarith : (N : ℝ) ≠ 0) this
        refine ⟨N, le_rfl, by rw [e2, hq]; ring, fun s hs hne h0 => ?_⟩
        have hs' : s < N := by omega
        have hs2 : (s : ℝ) + 1 ≤ N := by exact_mod_cast hs'
        have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        rw [e1 s hs', hq] at h0
        have a1 : (N - p) * (s * (s + 1)) + p * ((N - s) * (N - s - 1)) = 0 := by linear_combination (N : ℝ) * h0
        have a2 : 0 ≤ (N - p) * (s * (s + 1)) := mul_nonneg (by linarith) (by positivity)
        have a3 : 0 ≤ p * ((N - s) * (N - s - 1)) := mul_nonneg h1.le (mul_nonneg (by linarith) (by linarith))
        have a4 : (N - p) * (s * (s + 1)) = 0 := by linarith
        have a5 : p * ((N - s) * (N - s - 1)) = 0 := by linarith
        have a6 := (mul_eq_zero.1 ((mul_eq_zero.1 a4).resolve_left (by linarith))).resolve_right (by linarith)
        have a7 := (mul_eq_zero.1 ((mul_eq_zero.1 a5).resolve_left h1.ne')).resolve_left (by linarith)
        linarith
    rw [show {t | t ≤ N ∧ tl N t (p, q) = 0} = {t} from Set.eq_singleton_iff_unique_mem.2 ⟨⟨ht, h0⟩, fun s hs => by by_contra hne; exact ho s hs.1 hne hs.2⟩, Set.ncard_singleton]
  · intro nv ns
    refine Set.eq_empty_of_forall_notMem ?_
    rintro t ⟨ht, h0⟩
    have b0 := h 0 (by omega)
    have bN := h N le_rfl
    have bN1 := h (N - 1) (by omega)
    rw [e1 0 (by omega)] at b0
    rw [e2] at bN
    rw [e1 (N - 1) (by omega), Nat.cast_sub (by omega)] at bN1
    push_cast at b0 bN1
    rcases Nat.lt_or_ge t N with ht' | ht'
    · rw [e1 t ht'] at h0
      have lo : (t : ℝ) ≤ p := by
        rcases Nat.eq_zero_or_pos t with rfl | hp
        · push_cast at h0 ⊢; nlinarith
        · have := h (t - 1) (by omega)
          rw [e1 (t - 1) (by omega), Nat.cast_sub hp] at this; push_cast at this; linarith
      have hi : p ≤ t + 1 := by
        rcases Nat.lt_or_ge (t + 1) N with h5 | h5
        · have := h (t + 1) (by omega)
          rw [e1 (t + 1) h5] at this; push_cast at this; linarith
        · have : (N : ℝ) = t + 1 := by exact_mod_cast (show N = t + 1 by omega)
          rw [this] at bN hN'; nlinarith
      rcases lo.eq_or_lt with h5 | h5
      · exact nv ⟨t, ht, Prod.ext h5.symm (by show q = _; rw [← h5] at h0; linarith)⟩
      · rcases hi.eq_or_lt with h6 | h6
        · exact nv ⟨t + 1, ht', Prod.ext (by push_cast; exact h6) (by push_cast; show q = _; rw [h6] at h0; linarith)⟩
        · refine ns (.inl ⟨t, ht', (seg_iff (by push_cast; linarith) _).2 ⟨h5, by push_cast; exact h6, by push_cast; linarith⟩⟩)
    · obtain rfl : t = N := by omega
      rw [e2] at h0
      have lo : 0 ≤ p := by nlinarith
      have hi : p ≤ t := by nlinarith
      rcases lo.eq_or_lt with h5 | h5
      · exact nv ⟨0, by omega, Prod.ext (by push_cast; exact h5.symm) (by push_cast; show q = _; rw [← h5] at h0; linarith)⟩
      · rcases hi.eq_or_lt with h6 | h6
        · exact nv ⟨t, le_rfl, Prod.ext h6 (by show q = _; rw [h6] at h0; linarith)⟩
        · refine ns (.inr ((seg_iff (by linarith) _).2 ⟨h5, h6, ?_⟩))
          simp only; linear_combination (-(t : ℝ)) * h0

/-- the function `v_t` as the vector of its coefficients of `1, x, x², z, z²` -/
def vVec (N t : ℕ) : Fin 5 → ℝ := if t < N then ![t * (t + 1), -(2 * t + 1), 1, 0, 0] else ![0, N, -1, 0, 0]
/-- the function `u_r` -/
def uVec (M r : ℕ) : Fin 5 → ℝ := if r < M then ![r * (r + 1), 0, 0, -(2 * r + 1), 1] else ![0, 0, 0, M, -1]
/-- `F̃(q)` for `q = (y,y')` -/
def tilde (e : Fin 5 → ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := e 0 + e 1 * q.1.1 + e 2 * q.1.2 + e 3 * q.2.1 + e 4 * q.2.2

/-- **(12.7).** The point of a form, and the number of the `v_t` and the `u_r` at which the form is 0. -/
theorem facet_points {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (ψ : Dual ℝ (Fin 5 → ℝ)) (h0 : ψ ≠ 0) (hv : ∀ t ≤ N, 0 ≤ ψ (vVec N t)) (hu : ∀ r ≤ M, 0 ≤ ψ (uVec M r)) :
    0 < ψ (Pi.single 0 1) ∧ ∃! q : (ℝ × ℝ) × (ℝ × ℝ), (∀ e, ψ e = ψ (Pi.single 0 1) * tilde e q) ∧
      ((IsVert N q.1 → {t | t ≤ N ∧ ψ (vVec N t) = 0}.ncard = 2) ∧ (InsideSide N q.1 → {t | t ≤ N ∧ ψ (vVec N t) = 0}.ncard = 1) ∧
        (¬ IsVert N q.1 → ¬ InsideSide N q.1 → {t | t ≤ N ∧ ψ (vVec N t) = 0} = ∅)) ∧
      ((IsVert M q.2 → {r | r ≤ M ∧ ψ (uVec M r) = 0}.ncard = 2) ∧ (InsideSide M q.2 → {r | r ≤ M ∧ ψ (uVec M r) = 0}.ncard = 1) ∧
        (¬ IsVert M q.2 → ¬ InsideSide M q.2 → {r | r ≤ M ∧ ψ (uVec M r) = 0} = ∅)) := by
  set c : Fin 5 → ℝ := fun k => ψ (Pi.single k 1) with hc
  have ex : ∀ e : Fin 5 → ℝ, ψ e = e 0 * c 0 + e 1 * c 1 + e 2 * c 2 + e 3 * c 3 + e 4 * c 4 := fun e => by
    conv_lhs => rw [← Finset.univ_sum_single e]
    rw [map_sum, Fin.sum_univ_five]
    have : ∀ k, ψ (Pi.single k (e k)) = e k * c k := fun k => by
      rw [show (Pi.single k (e k) : Fin 5 → ℝ) = e k • Pi.single k 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    rw [this, this, this, this, this]
  have v1 : ∀ t, t < N → ψ (vVec N t) = t * (t + 1) * c 0 - (2 * t + 1) * c 1 + c 2 := fun t ht => by rw [ex, vVec, ite_eq_left ht]; simp; ring
  have v2 : ψ (vVec N N) = N * c 1 - c 2 := by rw [ex, vVec, ite_eq_right (lt_irrefl N)]; simp; ring
  have u1 : ∀ r, r < M → ψ (uVec M r) = r * (r + 1) * c 0 - (2 * r + 1) * c 3 + c 4 := fun t ht => by rw [ex, uVec, ite_eq_left ht]; simp; ring
  have u2 : ψ (uVec M M) = M * c 3 - c 4 := by rw [ex, uVec, ite_eq_right (lt_irrefl M)]; simp; ring
  have edge : ∀ (K : ℕ) (a b : ℝ), 2 ≤ K → 0 ≤ (0 : ℕ) * ((0 : ℕ) + 1) * c 0 - (2 * (0 : ℕ) + 1) * a + b → 0 ≤ ((K - 1 : ℕ) : ℝ) * ((K - 1 : ℕ) + 1) * c 0 - (2 * ((K - 1 : ℕ) : ℝ) + 1) * a + b → 0 ≤ K * a - b →
      0 ≤ c 0 ∧ (c 0 = 0 → a = 0 ∧ b = 0) := by
    intro K a b hK h1 h2 h3
    rw [Nat.cast_sub (by omega)] at h2
    push_cast at h1 h2
    have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
    constructor
    · by_contra hneg
      have : 0 < (K : ℝ) * (K - 1) := by nlinarith
      nlinarith [mul_pos this (by linarith : 0 < -c 0)]
    · intro h4
      rw [h4] at h1 h2
      have a1 : b = a := by linarith
      have a2 : ((K : ℝ) - 1) * a = 0 := by linarith
      have a3 := (mul_eq_zero.1 a2).resolve_left (by linarith)
      exact ⟨a3, by rw [a1, a3]⟩
  obtain ⟨p1, p2⟩ := edge N (c 1) (c 2) hN (by rw [← v1 0 (by omega)]; exact hv 0 (by omega)) (by rw [← v1 (N - 1) (by omega)]; exact hv _ (by omega)) (by rw [← v2]; exact hv N le_rfl)
  obtain ⟨-, p3⟩ := edge M (c 3) (c 4) hM (by rw [← u1 0 (by omega)]; exact hu 0 (by omega)) (by rw [← u1 (M - 1) (by omega)]; exact hu _ (by omega)) (by rw [← u2]; exact hu M le_rfl)
  have pos : 0 < c 0 := lt_of_le_of_ne p1 fun h => h0 (LinearMap.ext fun e => by
    rw [ex, (p2 h.symm).1, (p2 h.symm).2, (p3 h.symm).1, (p3 h.symm).2, ← h]; simp)
  have tv : ∀ t ≤ N, ψ (vVec N t) = c 0 * tl N t (c 1 / c 0, c 2 / c 0) := fun t ht => by
    rcases Nat.lt_or_ge t N with h | h
    · rw [v1 t h, tl, ite_eq_left h]; field_simp; ring
    · obtain rfl : t = N := by omega
      rw [v2, tl, ite_eq_right (lt_irrefl t)]; field_simp
  have tu : ∀ t ≤ M, ψ (uVec M t) = c 0 * tl M t (c 3 / c 0, c 4 / c 0) := fun t ht => by
    rcases Nat.lt_or_ge t M with h | h
    · rw [u1 t h, tl, ite_eq_left h]; field_simp; ring
    · obtain rfl : t = M := by omega
      rw [u2, tl, ite_eq_right (lt_irrefl t)]; field_simp
  have sv : {t | t ≤ N ∧ ψ (vVec N t) = 0} = {t | t ≤ N ∧ tl N t (c 1 / c 0, c 2 / c 0) = 0} := by
    ext t; exact and_congr_right fun ht => by rw [tv t ht, mul_eq_zero, or_iff_right pos.ne']
  have su : {t | t ≤ M ∧ ψ (uVec M t) = 0} = {t | t ≤ M ∧ tl M t (c 3 / c 0, c 4 / c 0) = 0} := by
    ext t; exact and_congr_right fun ht => by rw [tu t ht, mul_eq_zero, or_iff_right pos.ne']
  refine ⟨pos, ((c 1 / c 0, c 2 / c 0), (c 3 / c 0, c 4 / c 0)), ⟨fun e => ?_, ?_, ?_⟩, ?_⟩
  · show ψ e = c 0 * _
    rw [ex, tilde]; field_simp
  · rw [sv]; exact plane_count hN _ fun t ht => nonneg_of_mul_nonneg_right (by rw [← tv t ht]; exact hv t ht) pos
  · rw [su]; exact plane_count hM _ fun t ht => nonneg_of_mul_nonneg_right (by rw [← tu t ht]; exact hu t ht) pos
  · rintro ⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩ ⟨hq, -⟩
    have g : ∀ k : Fin 5, c k = c 0 * tilde (Pi.single k 1) ((q1, q2), (q3, q4)) := fun k => hq _
    have g1 := g 1
    have g2 := g 2
    have g3 := g 3
    have g4 := g 4
    simp [tilde] at g1 g2 g3 g4
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp only <;> rw [eq_div_iff pos.ne'] <;> linarith

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.facet_points
