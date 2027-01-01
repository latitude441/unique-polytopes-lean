/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 1, the idea: the closed polygon forces κ = 2cos(2π/n), and the further caps force κ = 2

SOURCE. "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", Section 1, the idea of the proof; Lemma 5.2 and Proposition 9.1.

=== HAND PROOF
1. `closed_polygon`. Put `e_k = α_{k+1} - α_k` and let `a` be the determinant of `e₀, e₁`. As `α₂` is not on the line `α₀α₁`, `a ≠ 0`. Let `s_k = det(e₀, e_k)/a`. Then `s₀ = 0`, `s₁ = 1`, `s_{k+2} = κs_{k+1} - s_k`, `s_n = 0` and `s_{n+1} = 1`. The sum `S_k = s_0 + ... + s_{k-1}` is `det(e₀, α_k - α₀)/a`. By convexity
`S_k > 0` for `2 ≤ k ≤ n - 1`.
If `κ ≥ 2`, then `s_{k+1} ≥ s_k + 1` for all `k`, so `s_n > 0`, a contradiction. If `κ ≤ -2`, then for `n ≥ 4` we have `S₃ = 1 + κ < 0`, a contradiction; for `n = 3` the equation `s₃ = 0`, with `S₃ = 0`, gives `κ = -1`, a contradiction.
So `κ = 2cos θ` with `0 < θ < π`. Then `s_k sin θ = sin kθ` and `S_k sin θ sin(θ/2) = sin((k-1)θ/2) sin(kθ/2)`. From `s_n = 0` and `s_{n+1} = 1` we get `cos nθ = 1`, so `nθ = 2πm` with `1 ≤ m < n/2`. Suppose `m ≥ 2`. Let `k` be the least number with `km ≥ n`. Then `3 ≤ k ≤ n - 1`, and
`(k-1)θ/2 < π ≤ kθ/2 < 2π`. So `S_k ≤ 0`, a contradiction. Hence `m = 1` and `θ = 2π/n`.
2. `caps_force_two`. By Proposition 9.1 there is an injective affine map `γ` with `A k = γ(k, k²)` for `0 ≤ k ≤ N`. Its linear part carries `(1, 2k + 1)` to `e_k`, and `(1, 2i - 1) + (1, 2i + 3) = 2(1, 2i + 1)`. So the recurrence holds with the number 2. As `e_1 ≠ 0`, no other number is possible. The same is true for the rows.

=== FIDELITY
Printed text: "In both cases the parallel chords give e_{i-1}+e_{i+1}=κe_i for the edge vectors e_i of the polar polygon, with one number κ. In the first case the polygon closes up after n steps, and this forces κ=2cos(2π/n). In the second case there is only an open chain of edges, and further caps force κ=2."
Lean: `closed_polygon` is for `n ≥ 3` points `α_t`, `t ∈ ℤ/n`, of the plane. "Polygon" is stated as: for each `i` all other points are strictly on one side of the line through `α_i` and `α_{i+1}`. Without this condition the statement is false (regular star polygons). The recurrence is a hypothesis for all `i`, with one number `κ`;
that the caps give it is Lemma 5.2. `caps_force_two` has the hypotheses of `UniquePolytopes.prop_integer` (Proposition 9.1), word for word: the caps of the open chain and the three level caps. Its conclusion is for the chain `A k`, `0 ≤ k ≤ N`, of the points of the columns and for the one of the rows: the recurrence holds with the number
`κ` if and only if `κ = 2`. The proof takes Proposition 9.1 as proved in Lean; the direct argument for `κ² = κ + 2` is in the proof of that proposition.
No cited hypothesis. The reader saw the Lean statements without their comments and without the paper; the words SAME and WEAKER are the result of a comparison of that reading with the text of the paper.
* closed_polygon : SAME: for each n ≥ 3 and each strictly convex n-gon with the recurrence. Convexity is the printed context (the polar polygon). The recurrence is a hypothesis, as in the sentence.
* caps_force_two : WEAKER by itself: that the facet forms `ψ`, the common point `o` and the points `α`, `β` exist for each polytope `Q` of the type is a hypothesis. The library theorem `PT4.PapForm.prop_8_2_a` (Proposition 8.2) says that they exist; the two
  theorems together give the printed clause.
-/

namespace UniquePolytopes.KappaForced

/-! ### 1. The closed polygon -/

/-- the determinant of `u, v` -/
def crs (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- the side of the point `r` of the line through `p` and `q`: positive on the left, negative on the right, 0 on the line -/
def side (p q r : ℝ × ℝ) : ℝ := crs (q - p) (r - p)

/-- the numbers of the proof: `s k` is the coefficient of `e₁` in `e_k`, and `S k` is the sum of the `s j` with `j < k` -/
theorem numbers {n : ℕ} (hn : 3 ≤ n) {κ : ℝ} {s S : ℕ → ℝ} (s0 : s 0 = 0) (s1 : s 1 = 1) (hs : ∀ k, s (k + 2) = κ * s (k + 1) - s k) (S0 : S 0 = 0)
    (hS : ∀ k, S (k + 1) = S k + s k) (pos : ∀ k, 2 ≤ k → k < n → 0 < S k) (c0 : s n = 0) (c1 : s (n + 1) = 1) (c2 : S n = 0) :
    κ = 2 * Real.cos (2 * Real.pi / n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have s2 : s 2 = κ := by rw [hs 0, s0, s1]; ring
  have S3 : S 3 = 1 + κ := by rw [hS 2, hS 1, hS 0, S0, s0, s1, s2]; ring
  have hlt : κ < 2 := by
    by_contra h
    push Not at h
    have grow : ∀ k, 0 ≤ s k ∧ s k + 1 ≤ s (k + 1) := by
      intro k
      induction k with
      | zero => rw [s0, s1]; norm_num
      | succ k ih =>
        refine ⟨by linarith [ih.1, ih.2], ?_⟩
        rw [hs k]
        nlinarith [ih.1, ih.2]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    linarith [(grow m).1, (grow m).2]
  have hgt : -2 < κ := by
    by_contra h
    push Not at h
    rcases Nat.lt_or_ge 3 n with h3 | h3
    · have := pos 3 (by norm_num) h3
      linarith
    · obtain rfl : n = 3 := by omega
      linarith
  let θ := Real.arccos (κ / 2)
  have c : κ = 2 * Real.cos θ := by rw [Real.cos_arccos (by linarith) (by linarith)]; ring
  have t0 : 0 < θ := Real.arccos_pos.2 (by linarith)
  have t1 : θ < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi _) fun h => by
    rw [show Real.cos θ = Real.cos Real.pi by rw [h], Real.cos_pi] at c; linarith
  have sp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi t0 t1
  -- the closed forms
  have fs : ∀ k : ℕ, s k * Real.sin θ = Real.sin (k * θ) ∧ s (k + 1) * Real.sin θ = Real.sin ((k + 1 : ℕ) * θ) := by
    intro k
    induction k with
    | zero => rw [s0, s1]; simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hs k, sub_mul, mul_assoc, ih.1, ih.2, c]
      have e1 : ((k : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      have e2 : ((k + 1 + 1 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      rw [e1, e2, Real.sin_sub, Real.sin_add]; ring
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = θ / 2 := ⟨_, rfl⟩
  have hθ : θ = 2 * φ := by linarith
  have fS : ∀ k : ℕ, S k * Real.sin θ * Real.sin φ = Real.sin ((k - 1 : ℝ) * φ) * Real.sin (k * φ) := by
    intro k
    induction k with
    | zero => rw [S0]; simp
    | succ k ih =>
      rw [hS k, add_mul, add_mul, ih, (fs k).1]
      have e1 : ((k + 1 : ℕ) - 1 : ℝ) * φ = k * φ := by push_cast; ring
      have e2 : ((k + 1 : ℕ) : ℝ) * φ = k * φ + φ := by push_cast; ring
      have e3 : ((k : ℝ) - 1) * φ = k * φ - φ := by ring
      have e4 : (k : ℝ) * θ = 2 * (k * φ) := by rw [hθ]; ring
      rw [e1, e2, e3, e4, Real.sin_two_mul, Real.sin_sub, Real.sin_add]; ring
  -- closing up
  have cn : Real.cos (n * θ) = 1 := by
    have h1 := (fs n).1
    have h2 := (fs n).2
    rw [c0, zero_mul] at h1
    rw [c1, one_mul, show ((n + 1 : ℕ) : ℝ) * θ = n * θ + θ by push_cast; ring, Real.sin_add, ← h1, zero_mul, zero_add] at h2
    exact (mul_right_cancel₀ sp.ne' (by rw [one_mul]; exact h2)).symm
  obtain ⟨m', hm'⟩ := (Real.cos_eq_one_iff _).1 cn
  have m0 : 0 < m' := by
    have : (0 : ℝ) < m' * (2 * Real.pi) := by rw [hm']; positivity
    exact_mod_cast pos_of_mul_pos_left this (by positivity)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, m' = m := ⟨m'.toNat, by omega⟩
  have hm : (m : ℝ) * (2 * Real.pi) = n * θ := by exact_mod_cast hm'
  have m1 : 1 ≤ m := by omega
  have m2 : 2 * m < n := by
    have : (m : ℝ) * (2 * Real.pi) < n * Real.pi := by rw [hm]; exact mul_lt_mul_of_pos_left t1 n0
    have : ((2 * m : ℕ) : ℝ) * Real.pi < n * Real.pi := by push_cast; linarith
    exact_mod_cast lt_of_mul_lt_mul_right this Real.pi_pos.le
  have fφ : (n : ℝ) * φ = m * Real.pi := by rw [hφ]; linarith
  have p0 : 0 < φ := by rw [hφ]; linarith
  have m3 : m = 1 := by
    by_contra hne
    have m4 : 2 ≤ m := by omega
    -- the first `k` with `k φ ≥ π`
    have ex : ∃ k : ℕ, n ≤ k * m := ⟨n, Nat.le_mul_of_pos_right _ (by omega)⟩
    classical
    let k := Nat.find ex
    have k1 : n ≤ k * m := Nat.find_spec ex
    have k3 : 3 ≤ k := by
      by_contra hk
      have : k * m ≤ 2 * m := Nat.mul_le_mul_right _ (by omega)
      omega
    have k2 : (k - 1) * m < n := by
      have := Nat.find_min ex (m := k - 1) (by omega)
      omega
    have k4 : k < n := by
      have : k ≤ n - 1 := Nat.find_min' ex (by
        have : (n - 1) * 2 ≤ (n - 1) * m := Nat.mul_le_mul_left _ m4
        omega)
      omega
    have q1 : Real.pi ≤ k * φ := by
      have : (n : ℝ) ≤ k * m := by exact_mod_cast k1
      have : (n : ℝ) * Real.pi ≤ n * (k * φ) := by
        calc (n : ℝ) * Real.pi ≤ k * m * Real.pi := mul_le_mul_of_nonneg_right this Real.pi_pos.le
          _ = n * (k * φ) := by rw [mul_assoc, ← fφ]; ring
      exact le_of_mul_le_mul_left this n0
    have q2 : ((k : ℝ) - 1) * φ < Real.pi := by
      have : ((k - 1 : ℕ) : ℝ) * m < n := by exact_mod_cast k2
      rw [Nat.cast_sub (by omega), Nat.cast_one] at this
      have : (n : ℝ) * (((k : ℝ) - 1) * φ) < n * Real.pi := by
        calc (n : ℝ) * (((k : ℝ) - 1) * φ) = ((k : ℝ) - 1) * m * Real.pi := by rw [mul_assoc _ (m : ℝ), ← fφ]; ring
          _ < n * Real.pi := mul_lt_mul_of_pos_right this Real.pi_pos
      exact lt_of_mul_lt_mul_left this n0.le
    have k3' : (3 : ℝ) ≤ k := by exact_mod_cast k3
    have u1 : 0 < Real.sin (((k : ℝ) - 1) * φ) := Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) p0) q2
    have u2 : Real.sin (k * φ) ≤ 0 := by
      have : 0 ≤ Real.sin (k * φ - Real.pi) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [show ((k : ℝ) - 1) * φ = k * φ - φ by ring])
      rw [Real.sin_sub_pi] at this
      linarith
    have u3 : 0 < S k * Real.sin θ * Real.sin φ := mul_pos (mul_pos (pos k (by omega) k4) sp) (Real.sin_pos_of_pos_of_lt_pi p0 (by linarith))
    rw [fS] at u3
    linarith [mul_nonpos_of_nonneg_of_nonpos u1.le u2]
  rw [c, show θ = 2 * Real.pi / n by rw [eq_div_iff n0.ne']; rw [m3] at hm; push_cast at hm; linarith]

/-- **Closing up forces `κ = 2cos(2π/n)`.** Let `α_t`, `t ∈ ℤ/n`, be the vertices of a convex polygon in their cyclic order: for each `i` all other vertices are strictly on one side of the line `α_i α_{i+1}`. If the edge vectors
`e_i = α_{i+1} - α_i` satisfy `e_{i-1} + e_{i+1} = κ e_i` for all `i`, then `κ = 2cos(2π/n)`. -/
theorem closed_polygon {n : ℕ} (hn : 3 ≤ n) (α : ZMod n → ℝ × ℝ)
    (conv : ∀ i t t', t ≠ i → t ≠ i + 1 → t' ≠ i → t' ≠ i + 1 → 0 < side (α i) (α (i + 1)) (α t) * side (α i) (α (i + 1)) (α t'))
    {κ : ℝ} (rec : ∀ i, (α i - α (i - 1)) + (α (i + 2) - α (i + 1)) = κ • (α (i + 1) - α i)) : κ = 2 * Real.cos (2 * Real.pi / n) := by
  have : NeZero n := ⟨by omega⟩
  let β : ℕ → ℝ × ℝ := fun k => α (k : ZMod n)
  let e : ℕ → ℝ × ℝ := fun k => β (k + 1) - β k
  have re : ∀ k, e (k + 2) = κ • e (k + 1) - e k := fun k => by
    have := rec ((k : ZMod n) + 1)
    simp only [e, β]
    push_cast
    rw [show (k : ZMod n) + 1 - 1 = k by ring, show (k : ZMod n) + 1 + 2 = k + 2 + 1 by ring, show (k : ZMod n) + 1 + 1 = k + 2 by ring] at this
    rw [show (k : ZMod n) + 1 + 1 = k + 2 by ring, ← this]; abel
  have ne : ∀ a b : ℕ, a < n → b < n → a ≠ b → (a : ZMod n) ≠ b := fun a b ha hb hab h => hab (by
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this)
  have b0 : α 0 = β 0 := by simp [β]
  have b1 : α (0 + 1) = β 1 := by simp [β]
  let P : ℕ → ℝ := fun k => side (β 0) (β 1) (β k)
  have cv : ∀ k l, 2 ≤ k → k < n → 2 ≤ l → l < n → 0 < P k * P l := fun k l k2 kn l2 ln => by
    have := conv 0 (k : ZMod n) (l : ZMod n) (by simpa using ne k 0 kn (by omega) (by omega)) (by simpa using ne k 1 kn (by omega) (by omega))
      (by simpa using ne l 0 ln (by omega) (by omega)) (by simpa using ne l 1 ln (by omega) (by omega))
    rwa [b0, b1] at this
  have a0 : P 2 ≠ 0 := fun h => by have := cv 2 2 le_rfl (by omega) le_rfl (by omega); rw [h, mul_zero] at this; exact lt_irrefl _ this
  have Pe : ∀ k, P (k + 1) = P k + crs (e 0) (e k) := fun k => by simp only [P, side, crs, e, Prod.fst_sub, Prod.snd_sub]; ring
  have P0 : P 0 = 0 := by simp [P, side, crs]
  have x0 : crs (e 0) (e 0) = 0 := by simp only [crs]; ring
  have P2 : P 2 = crs (e 0) (e 1) := by rw [Pe 1, Pe 0, P0, x0]; ring
  have bn : ∀ k, β (n + k) = β k := fun k => by simp [β]
  have en : ∀ k, e (n + k) = e k := fun k => by simp only [e]; rw [add_assoc, bn, bn]
  refine numbers hn (s := fun k => crs (e 0) (e k) / P 2) (S := fun k => P k / P 2) (by simp [x0]) (by simp only [P2]; rw [← P2]; exact div_self a0) (fun k => ?_) (by simp [P0]) (fun k => ?_)
    (fun k k2 kn => ?_) ?_ ?_ ?_
  · simp only [re k, crs, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · simp only [Pe k]; ring
  · have := cv k 2 k2 kn le_rfl (by omega)
    show 0 < P k / P 2
    rw [show P k / P 2 = P k * P 2 / (P 2) ^ 2 by field_simp]
    positivity
  · show crs (e 0) (e (n + 0)) / P 2 = 0
    rw [show e (n + 0) = e 0 from en 0, x0, zero_div]
  · show crs (e 0) (e (n + 1)) / P 2 = 1
    rw [show e (n + 1) = e 1 from en 1, ← P2, div_self a0]
  · show side (β 0) (β 1) (β (n + 0)) / P 2 = 0
    rw [show β (n + 0) = β 0 from bn 0]; simp [side, crs]

/-! ### 2. The further caps -/

/-- on the points `(k, k²)` the recurrence has only the number 2 -/
theorem parabola_two {E : Type*} [AddCommGroup E] [Module ℝ E] {γ : (ℝ × ℝ) →ᵃ[ℝ] E} (inj : Function.Injective γ) {N : ℤ} (hN : 3 ≤ N) {A : ℤ → E}
    (hA : ∀ k : ℤ, 0 ≤ k → k ≤ N → A k = γ ((k : ℝ), (k : ℝ) ^ 2)) (κ : ℝ) :
    (∀ i : ℤ, 1 ≤ i → i ≤ N - 2 → (A i - A (i - 1)) + (A (i + 2) - A (i + 1)) = κ • (A (i + 1) - A i)) ↔ κ = 2 := by
  have L : ∀ p q, γ p - γ q = γ.linear (p - q) := fun p q => (γ.linear_apply_vsub p q).symm
  have ed : ∀ k : ℤ, 0 ≤ k → k + 1 ≤ N → A (k + 1) - A k = γ.linear (1, 2 * k + 1) := fun k h1 h2 => by
    rw [hA k h1 (by omega), hA (k + 1) (by omega) h2, L]
    congr 1
    refine Prod.ext (by simp) ?_
    simp; ring
  have key : ∀ i : ℤ, 1 ≤ i → i ≤ N - 2 → (A i - A (i - 1)) + (A (i + 2) - A (i + 1)) = (2 : ℝ) • (A (i + 1) - A i) := fun i h1 h2 => by
    have a := ed (i - 1) (by omega) (by omega)
    have b := ed i (by omega) (by omega)
    have c := ed (i + 1) (by omega) (by omega)
    rw [sub_add_cancel] at a
    rw [show i + 1 + 1 = i + 2 by ring] at c
    rw [a, b, c, ← map_add, ← map_smul]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  constructor
  · intro h
    have h1 := h 1 le_rfl (by omega)
    rw [key 1 le_rfl (by omega), ← sub_eq_zero, ← sub_smul] at h1
    rcases smul_eq_zero.1 h1 with h2 | h2
    · linarith
    · rw [ed 1 (by norm_num) (by omega)] at h2
      have := (γ.linear_injective_iff.2 inj) (h2.trans (map_zero _).symm)
      simpa using congrArg Prod.fst this
  · rintro rfl
    exact key

section
open Module
open PT4.Arith
open PT4.PapForm
open PaperU
variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}

/-- **The further caps force `κ = 2`.** The hypotheses are those of Proposition 9.1: `Q` is a realization of the type of `P`, `α` and `β` are the points of the columns and the rows, and the set of caps contains the caps `D`, `X`, `D'`, `X'` in the ranges of the
proposition and the three level caps. Let `A k` be the point of the column of the integer `k`, `0 ≤ k ≤ N`. The recurrence `e_{i-1} + e_{i+1} = κ e_i` for the edge vectors `e_i = A (i+1) - A i` holds on the open chain, that is for `1 ≤ i ≤ N - 2`, if and only if
`κ = 2`. The same is true for the rows. -/
theorem caps_force_two (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {μ : Type} (q : μ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ μ) (hσ : PU6.IsCombIso p q σ)
    (ψ : ZMod n → ZMod m → Dual ℝ E5) (hψ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))) (C : Centre8 x z (Xq q σ) ψ o α β)
    {N M : ℤ} (hcol : ∀ k : ℤ, 0 ≤ k → k ≤ N → ∃ t, t < n ∧ x t = k) (hrow : ∀ k : ℤ, 0 ≤ k → k ≤ M → ∃ r, r < m ∧ z r = k)
    (hD : ∀ i : ℤ, 1 ≤ i → i ≤ N - 2 → ∃ j : ℝ, HasCap n m x z CC (fD i j) (cD i j))
    (hX : ∀ i : ℤ, 2 ≤ i → i ≤ N - 2 → ∃ j : ℝ, HasCap n m x z CC (fX i j) (cX i j))
    (hD' : ∀ j : ℤ, 1 ≤ j → j ≤ M - 2 → ∃ i : ℝ, HasCap n m x z CC (fD' i j) (cD' i j))
    (hX' : ∀ j : ℤ, 2 ≤ j → j ≤ M - 2 → ∃ i : ℝ, HasCap n m x z CC (fX' i j) (cX' i j))
    {c d c' e e' : ℤ} (hc4 : 4 ≤ c ∧ c ≤ N - 4) (hd4 : 4 ≤ d ∧ d ≤ N - 4) (hc8 : 8 ≤ c' ∧ c' ≤ M - 8) (he8 : 8 ≤ e ∧ e ≤ N - 8) (he4 : 4 ≤ e' ∧ e' ≤ M - 4)
    (hL1 : HasCap n m x z CC (fL1 c c') (cL1 c c')) (hL2 : HasCap n m x z CC (fL2 d c') (cL2 d c')) (hL3 : HasCap n m x z CC (fL3 e e') (cL3 e e')) :
    (∀ A : ℤ → Dual ℝ (V8 (Xq q σ)), (∀ (k : ℤ) (t : ZMod n), 0 ≤ k → k ≤ N → x t.val = k → A k = α t) → ∀ κ : ℝ,
      (∀ i : ℤ, 1 ≤ i → i ≤ N - 2 → (A i - A (i - 1)) + (A (i + 2) - A (i + 1)) = κ • (A (i + 1) - A i)) ↔ κ = 2) ∧
    ∀ B : ℤ → Dual ℝ (U8 (Xq q σ)), (∀ (k : ℤ) (r : ZMod m), 0 ≤ k → k ≤ M → z r.val = k → B k = β r) → ∀ κ : ℝ,
      (∀ i : ℤ, 1 ≤ i → i ≤ M - 2 → (B i - B (i - 1)) + (B (i + 2) - B (i + 1)) = κ • (B (i + 1) - B i)) ↔ κ = 2 := by
  obtain ⟨⟨γ, i1, -, g1⟩, γ', i2, -, g2'⟩ := UniquePolytopes.prop_integer hn hm hx hz hc g2 g3 g4 hp q hq σ hσ ψ hψ o α β C hcol hrow hD hX hD' hX' hc4 hd4 hc8 he8 he4 hL1 hL2 hL3
  refine ⟨fun A hA κ => parabola_two i1 (by omega) (fun k h1 h2 => ?_) κ, fun B hB κ => parabola_two i2 (by omega) (fun k h1 h2 => ?_) κ⟩
  · obtain ⟨t, ht, e⟩ := hcol k h1 h2
    have e' : x (t : ZMod n).val = k := by rw [ZMod.val_natCast_of_lt ht, e]
    rw [hA k t h1 h2 e', g1 k t h1 h2 e']
  · obtain ⟨t, ht, e⟩ := hrow k h1 h2
    have e' : z (t : ZMod m).val = k := by rw [ZMod.val_natCast_of_lt ht, e]
    rw [hB k t h1 h2 e', g2' k t h1 h2 e']

end

end UniquePolytopes.KappaForced

#print axioms UniquePolytopes.KappaForced.closed_polygon
#print axioms UniquePolytopes.KappaForced.caps_force_two
