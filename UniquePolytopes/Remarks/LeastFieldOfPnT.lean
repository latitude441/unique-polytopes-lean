/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.LeastField
public import UniquePolytopes.Solution

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The least field of P_{n,T}

HAND PROOF. Put `theta = 2 pi / n` and `c = cos theta`. (1) If `c` is in `L`: divide the sine coordinates of both planes by `sin theta`. This is a linear map. The new coordinates are
polynomials in `c`, because `cos t theta`, `sin (t theta) / sin theta` and `tan (theta/2) / sin theta = (1 - c) / sin^2 theta` lie in `Q(c)`. So there is a realization over `L`.
(2) Let `w` be a realization over `L`. By Theorem 3.4 the isomorphism is induced by a projective map, so the vectors `(1, w)` are the vectors `(1, v)` up to a linear map and nonzero factors.
With `k = 1 + 2c` one has `v_{t+3} = v_t - k v_{t+1} + k v_{t+2}` for the vectors `(1, v_t)`. So in the basis `v_0, v_1, v_2` the vectors are `v_3 = (1, -k, k)` and
`v_4 = (k, 1 - k^2, k^2 - k)`. For the coordinates `A` of `v_3` and `B` of `v_4` the
number `(A_0 B_2) / (A_2 B_0) = 1 - 1/k` does not change under factors of the five vectors, so it lies in `L`, and with it `k` and `c`.

PRINTED TEXT.
Proposition 11.4:
Let $P_{n,T}$ be as in Theorem 3.4. For each subfield $L$ of $\mathbb{R}$, the polytope $P_{n,T}$ has a realization over $L$ if and only if $\cos(2\pi/n)\in L$.

STATEMENTS.
* `least_field_PnT` : as printed, for each family `p` whose set of points is the set of the vertices of `P_{n,T}` and that is a polytope with these points as its vertices. `n >= 42` is prime to 5, and `T` is allowed, as in Theorem 3.4.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* `least_field_PnT` : SAME. That the points are the vertices of a polytope is a hypothesis; Theorem 3.4 gives it.
-/

namespace UniquePolytopes.Strength

open Module Matrix UniquePolytopes.Challenge

/-! ### 1. Sines and cosines of the multiples of an angle -/

theorem trig_mem (L : Subfield ℝ) (θ : ℝ) (hs : Real.sin θ ≠ 0) (hc : Real.cos θ ∈ L) (t : ℕ) :
    Real.cos (t * θ) ∈ L ∧ Real.sin (t * θ) / Real.sin θ ∈ L := by
  induction t with
  | zero => simp [L.one_mem, L.zero_mem]
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : ((t + 1 : ℕ) : ℝ) * θ = t * θ + θ := by push_cast; ring
    have sq : Real.sin θ * Real.sin θ ∈ L := by
      have : Real.sin θ * Real.sin θ = 1 - Real.cos θ * Real.cos θ := by linear_combination Real.sin_sq_add_cos_sq θ
      rw [this]; exact L.sub_mem L.one_mem (L.mul_mem hc hc)
    rw [e, Real.cos_add, Real.sin_add]
    constructor
    · have : Real.cos (t * θ) * Real.cos θ - Real.sin (t * θ) * Real.sin θ = Real.cos (t * θ) * Real.cos θ - Real.sin (t * θ) / Real.sin θ * (Real.sin θ * Real.sin θ) := by
        field_simp
      rw [this]; exact L.sub_mem (L.mul_mem h1 hc) (L.mul_mem h2 sq)
    · have : (Real.sin (t * θ) * Real.cos θ + Real.cos (t * θ) * Real.sin θ) / Real.sin θ = Real.sin (t * θ) / Real.sin θ * Real.cos θ + Real.cos (t * θ) := by
        field_simp
      rw [this]; exact L.add_mem (L.mul_mem h2 hc) h1

section
variable {n : ℕ}

theorem theta_bounds (hn : 42 ≤ n) : 0 < theta n ∧ theta n < 1 := by
  have h : (42 : ℝ) ≤ n := by exact_mod_cast hn
  have := Real.pi_pos; have := Real.pi_lt_four
  unfold theta
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]; linarith

theorem cos_half (hn : 42 ≤ n) : 0 < Real.cos (theta n / 2) := by
  obtain ⟨h1, h2⟩ := theta_bounds hn
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

theorem sin_pos' (hn : 42 ≤ n) : 0 < Real.sin (theta n) := by
  obtain ⟨h1, h2⟩ := theta_bounds hn
  exact Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_gt_three])

theorem c_bounds (hn : 42 ≤ n) : 0 < c n ∧ c n < 1 := by
  obtain ⟨h1, h2⟩ := theta_bounds hn
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩, ?_⟩
  have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three]) h1
  rwa [Real.cos_zero] at this

/-- the coordinates of `v_t` without half angles -/
theorem vertex_eq (hn : 42 ≤ n) (t : ZMod n) : vertex t = ![Real.cos (angle t) - Real.sin (angle t) * ((1 - c n) / Real.sin (theta n)),
    Real.sin (angle t) + Real.cos (angle t) * ((1 - c n) / Real.sin (theta n))] := by
  have h := (cos_half hn).ne'
  have hs := (sin_pos' hn).ne'
  have e : Real.sin (theta n / 2) / Real.cos (theta n / 2) = (1 - c n) / Real.sin (theta n) := by
    have e1 : Real.sin (theta n) = 2 * Real.sin (theta n / 2) * Real.cos (theta n / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
    have e2 : c n = 1 - 2 * Real.sin (theta n / 2) ^ 2 := by
      unfold c; have h1 := Real.cos_two_mul (theta n / 2); rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h1; have := Real.sin_sq_add_cos_sq (theta n / 2); linarith
    rw [div_eq_div_iff h hs, e1, e2]; ring
  rw [← e]
  unfold vertex
  rw [Real.cos_add, Real.sin_add]
  congr 1
  · field_simp
  · congr 1; field_simp

/-! ### 2. A realization over each field that contains `cos (2π/n)` -/

/-- the second coordinate of each factor is divided by `sin θ` -/
noncomputable def scl (n : ℕ) (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 0, x 1 / Real.sin (theta n), x 2, x 3 / Real.sin (theta n)]

theorem scl_mem (hn : 42 ≤ n) (L : Subfield ℝ) (hc : Real.cos (theta n) ∈ L) (T : Finset (ZMod n × ZMod n)) (x : Fin 4 → ℝ) (hx : x ∈ points T) (i : Fin 4) :
    scl n x i ∈ L := by
  have hs := (sin_pos' hn).ne'
  have hc' : c n ∈ L := hc
  have two : (2 : ℝ) ∈ L := ofNat_mem L 2
  have tr : ∀ t : ZMod n, Real.cos (angle t) ∈ L ∧ Real.sin (angle t) / Real.sin (theta n) ∈ L := fun t => trig_mem L (theta n) hs hc t.val
  have sq : Real.sin (theta n) * Real.sin (theta n) = 1 - c n * c n := by unfold c; linear_combination Real.sin_sq_add_cos_sq (theta n)
  have sqL : Real.sin (theta n) * Real.sin (theta n) ∈ L := by rw [sq]; exact L.sub_mem L.one_mem (L.mul_mem hc' hc')
  have ve : ∀ t : ZMod n, vertex t 0 ∈ L ∧ vertex t 1 / Real.sin (theta n) ∈ L := fun t => by
    obtain ⟨h1, h2⟩ := tr t
    have d := L.sub_mem L.one_mem hc'
    rw [vertex_eq hn]
    constructor
    · show Real.cos (angle t) - Real.sin (angle t) * ((1 - c n) / Real.sin (theta n)) ∈ L
      have : Real.sin (angle t) * ((1 - c n) / Real.sin (theta n)) = Real.sin (angle t) / Real.sin (theta n) * (1 - c n) := by ring
      rw [this]; exact L.sub_mem h1 (L.mul_mem h2 d)
    · show (Real.sin (angle t) + Real.cos (angle t) * ((1 - c n) / Real.sin (theta n))) / Real.sin (theta n) ∈ L
      have : (Real.sin (angle t) + Real.cos (angle t) * ((1 - c n) / Real.sin (theta n))) / Real.sin (theta n) =
          Real.sin (angle t) / Real.sin (theta n) + Real.cos (angle t) * (1 - c n) / (Real.sin (theta n) * Real.sin (theta n)) := by
        field_simp
      rw [this]; exact L.add_mem h2 (L.div_mem (L.mul_mem h1 d) sqL)
  -- the coordinates of the points
  have pr : ∀ (k : ℝ) (y z : Fin 2 → ℝ), k ∈ L → y 0 ∈ L → y 1 / Real.sin (theta n) ∈ L → z 0 ∈ L → z 1 / Real.sin (theta n) ∈ L → ∀ i, scl n (k • pair y z) i ∈ L := by
    intro k y z hk h0 h1 h2 h3 i
    have e : scl n (k • pair y z) = ![k * y 0, k * (y 1 / Real.sin (theta n)), k * z 0, k * (z 1 / Real.sin (theta n))] := by
      unfold scl pair
      funext i
      fin_cases i
      · rfl
      · exact mul_div_assoc _ _ _
      · rfl
      · exact mul_div_assoc _ _ _
    rw [e]
    fin_cases i
    · exact L.mul_mem hk h0
    · exact L.mul_mem hk h1
    · exact L.mul_mem hk h2
    · exact L.mul_mem hk h3
  have sm : ∀ (k : ℝ) (y : Fin 2 → ℝ), k ∈ L → y 0 ∈ L ∧ y 1 / Real.sin (theta n) ∈ L → (k • y) 0 ∈ L ∧ (k • y) 1 / Real.sin (theta n) ∈ L := fun k y hk h =>
    ⟨L.mul_mem hk h.1, by show k * y 1 / _ ∈ L; rw [mul_div_assoc]; exact L.mul_mem hk h.2⟩
  have at' : ∀ t : ZMod n, a t 0 ∈ L ∧ a t 1 / Real.sin (theta n) ∈ L := tr
  have ze : (0 : Fin 2 → ℝ) 0 ∈ L ∧ (0 : Fin 2 → ℝ) 1 / Real.sin (theta n) ∈ L := by simp [L.zero_mem]
  have k1 : 1 + 2 * c n ∈ L := L.add_mem L.one_mem (L.mul_mem two hc')
  have k2 : 2 * c n * (1 + c n) ∈ L := L.mul_mem (L.mul_mem two hc') (L.add_mem L.one_mem hc')
  have k3 : 1 + c n ∈ L := L.add_mem L.one_mem hc'
  have all : ∀ (k : ℝ) (y z : Fin 2 → ℝ), k ∈ L → (y 0 ∈ L ∧ y 1 / Real.sin (theta n) ∈ L) → (z 0 ∈ L ∧ z 1 / Real.sin (theta n) ∈ L) → ∀ i, scl n (k • pair y z) i ∈ L :=
    fun k y z hk hy hz => pr k y z hk hy.1 hy.2 hz.1 hz.2
  have i1 : ∀ {k : ℝ}, k ∈ L → 1 / k ∈ L := fun h => L.div_mem L.one_mem h
  rcases hx with ⟨t, rfl⟩ | ⟨r, rfl⟩ | ⟨i', j, h⟩
  · rw [← one_smul ℝ (pair (vertex t) 0)]; exact all _ _ _ L.one_mem (ve t) ze i
  · rw [← one_smul ℝ (pair 0 (vertex r))]; exact all _ _ _ L.one_mem ze (ve r) i
  · rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact all _ _ _ (i1 k2) (at' _) (sm _ _ k1 (at' _)) i
    · exact all _ _ _ (i1 k2) (sm _ _ k1 (at' _)) (at' _) i
    · exact all _ _ _ (i1 k1) (ve _) (sm _ _ two (at' _)) i
    · exact all _ _ _ (i1 k1) (sm _ _ two (at' _)) (ve _) i
    · exact all _ _ _ (i1 k3) (at' _) (at' _) i

theorem scl_proj (hn : 42 ≤ n) {ι : Type} (p : ι → Fin 4 → ℝ) : IsProjIso p (fun i => scl n (p i)) (Equiv.refl ι) := by
  have hs := (sin_pos' hn).ne'
  let D : Fin 4 → ℝ := ![1, (Real.sin (theta n))⁻¹, 1, (Real.sin (theta n))⁻¹]
  have hD : ∀ i, D i ≠ 0 := by intro i; fin_cases i <;> simp [D, hs]
  refine ⟨(LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ (D i) (hD i)), fun _ => 1, fun i => ⟨one_pos, ?_⟩⟩
  rw [one_smul]
  refine Prod.ext rfl (funext fun k => ?_)
  show D k * p i k = scl n (p i) k
  fin_cases k <;> simp [D, scl, div_eq_inv_mul]

/-! ### 3. Each realization needs `cos (2π/n)` -/

/-- the vector of the vertex `v_j` of the first polygon, for `j = 0, 1, 2, ...` -/
noncomputable def pv (n j : ℕ) : ℝ × (Fin 4 → ℝ) := (1, pair (vertex ((j : ℕ) : ZMod n)) 0)

theorem pv_rec (hn : 42 ≤ n) (j : ℕ) (hj : j ≤ 1) : pv n (j + 3) = pv n j - (1 + 2 * c n) • pv n (j + 1) + (1 + 2 * c n) • pv n (j + 2) := by
  have ang : ∀ k : ℕ, k < 42 → angle ((k : ℕ) : ZMod n) = k * theta n := fun k hk => by unfold angle; rw [ZMod.val_natCast_of_lt (by omega)]
  have key : ∀ φ : ℝ, Real.cos (φ + 3 * theta n) = Real.cos φ - (1 + 2 * c n) * Real.cos (φ + theta n) + (1 + 2 * c n) * Real.cos (φ + 2 * theta n) ∧
      Real.sin (φ + 3 * theta n) = Real.sin φ - (1 + 2 * c n) * Real.sin (φ + theta n) + (1 + 2 * c n) * Real.sin (φ + 2 * theta n) := by
    intro φ
    have s2 := Real.sin_sq_add_cos_sq (theta n)
    have c2 : Real.cos (2 * theta n) = 2 * Real.cos (theta n) ^ 2 - 1 := Real.cos_two_mul _
    have c3 : Real.cos (3 * theta n) = 4 * Real.cos (theta n) ^ 3 - 3 * Real.cos (theta n) := Real.cos_three_mul _
    have t2 : Real.sin (2 * theta n) = 2 * Real.sin (theta n) * Real.cos (theta n) := Real.sin_two_mul _
    have t3 : Real.sin (3 * theta n) = 3 * Real.sin (theta n) - 4 * Real.sin (theta n) ^ 3 := Real.sin_three_mul _
    have t3' : Real.sin (3 * theta n) = Real.sin (theta n) * (4 * Real.cos (theta n) ^ 2 - 1) := by rw [t3]; linear_combination (-4 * Real.sin (theta n)) * s2
    unfold c
    simp only [Real.cos_add, Real.sin_add, c2, c3, t2, t3']
    constructor <;> ring
  have hq := (cos_half hn).ne'
  have e : ∀ k : ℕ, k < 42 → vertex ((k : ℕ) : ZMod n) = ![Real.cos (theta n / 2 + k * theta n) / Real.cos (theta n / 2), Real.sin (theta n / 2 + k * theta n) / Real.cos (theta n / 2)] := fun k hk => by
    unfold vertex; rw [ang k hk, add_comm]
  obtain ⟨k1, k2⟩ := key (theta n / 2 + j * theta n)
  have a1 : theta n / 2 + ((j + 1 : ℕ) : ℝ) * theta n = theta n / 2 + j * theta n + theta n := by push_cast; ring
  have a2 : theta n / 2 + ((j + 2 : ℕ) : ℝ) * theta n = theta n / 2 + j * theta n + 2 * theta n := by push_cast; ring
  have a3 : theta n / 2 + ((j + 3 : ℕ) : ℝ) * theta n = theta n / 2 + j * theta n + 3 * theta n := by push_cast; ring
  unfold pv
  rw [e j (by omega), e (j + 1) (by omega), e (j + 2) (by omega), e (j + 3) (by omega), a1, a2, a3, k1, k2]
  refine Prod.ext ?_ (funext fun i => ?_)
  · show (1 : ℝ) = 1 - (1 + 2 * c n) * 1 + (1 + 2 * c n) * 1; ring
  · fin_cases i <;> simp [pair] <;> ring

/-- `v_0, v_1, v_2` are not on a line -/
theorem pv_indep (hn : 42 ≤ n) : LinearIndependent ℝ fun j : Fin 3 => pv n j := by
  have ang : ∀ k : ℕ, k < 42 → angle ((k : ℕ) : ZMod n) = k * theta n := fun k hk => by unfold angle; rw [ZMod.val_natCast_of_lt (by omega)]
  have hs := sin_pos' hn
  obtain ⟨c0, c1⟩ := c_bounds hn
  have hq := (cos_half hn).ne'
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have h0 := congrArg Prod.fst hg
  have h1 := congrFun (congrArg Prod.snd hg) 0
  have h2 := congrFun (congrArg Prod.snd hg) 1
  -- the forms `1 - a_t . y`
  have val : ∀ k : ℕ, k < 3 → ∀ φ : ℝ, Real.cos φ * vertex ((k : ℕ) : ZMod n) 0 + Real.sin φ * vertex ((k : ℕ) : ZMod n) 1 = Real.cos (k * theta n + theta n / 2 - φ) / Real.cos (theta n / 2) := by
    intro k hk φ
    unfold vertex; rw [ang k (by omega), Real.cos_sub]; simp; ring
  have form : ∀ φ : ℝ, g 0 * (1 - Real.cos (theta n / 2 - φ) / Real.cos (theta n / 2)) + g 1 * (1 - Real.cos (theta n + theta n / 2 - φ) / Real.cos (theta n / 2)) +
      g 2 * (1 - Real.cos (2 * theta n + theta n / 2 - φ) / Real.cos (theta n / 2)) = 0 := by
    intro φ
    have v0 := val 0 (by omega) φ; have v1 := val 1 (by omega) φ; have v2 := val 2 (by omega) φ
    have h0 : g 0 * 1 + g 1 * 1 + g 2 * 1 = 0 := h0
    have h1 : g 0 * vertex ((0 : ℕ) : ZMod n) 0 + g 1 * vertex ((1 : ℕ) : ZMod n) 0 + g 2 * vertex ((2 : ℕ) : ZMod n) 0 = 0 := h1
    have h2 : g 0 * vertex ((0 : ℕ) : ZMod n) 1 + g 1 * vertex ((1 : ℕ) : ZMod n) 1 + g 2 * vertex ((2 : ℕ) : ZMod n) 1 = 0 := h2
    push_cast at v0 v1 v2
    rw [zero_mul, zero_add] at v0; rw [one_mul] at v1
    rw [← v0, ← v1, ← v2]
    push_cast at h1 h2
    linear_combination h0 - Real.cos φ * h1 - Real.sin φ * h2
  have triple : Real.cos (3 * (theta n / 2)) / Real.cos (theta n / 2) = 2 * c n - 1 := by
    rw [Real.cos_three_mul, div_eq_iff hq]
    have : c n = 2 * Real.cos (theta n / 2) ^ 2 - 1 := by unfold c; rw [← Real.cos_two_mul]; congr 1; ring
    rw [this]; ring
  have f1 := form (theta n)
  have f2 := form (2 * theta n)
  rw [show theta n / 2 - theta n = -(theta n / 2) by ring, show theta n + theta n / 2 - theta n = theta n / 2 by ring, show 2 * theta n + theta n / 2 - theta n = 3 * (theta n / 2) by ring,
    Real.cos_neg, div_self hq, triple] at f1
  rw [show theta n / 2 - 2 * theta n = -(3 * (theta n / 2)) by ring, show theta n + theta n / 2 - 2 * theta n = -(theta n / 2) by ring, show 2 * theta n + theta n / 2 - 2 * theta n = theta n / 2 by ring,
    Real.cos_neg, Real.cos_neg, div_self hq, triple] at f2
  have g2 : g 2 = 0 := by
    have : g 2 * (2 * (1 - c n)) = 0 := by linear_combination f1
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  have g0 : g 0 = 0 := by
    have : g 0 * (2 * (1 - c n)) = 0 := by linear_combination f2
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  have g1 : g 1 = 0 := by
    have h0 : g 0 * 1 + g 1 * 1 + g 2 * 1 = 0 := h0
    rw [g0, g2] at h0; linarith
  intro i; fin_cases i; exacts [g0, g1, g2]

/-- **The least field of `P_{n,T}`.** Each family that lists the vertices of `P_{n,T}` has a realization over a subfield `L` of `ℝ` if and only if `cos (2π/n) ∈ L`. -/
theorem least_field_PnT (hn : 42 ≤ n) (h5 : n.Coprime 5) (T : Finset (ZMod n × ZMod n)) (hT : Allowed T) {ι : Type} [Fintype ι] (p : ι → Fin 4 → ℝ)
    (hr : Set.range p = points T) (hp : IsPolytope p) (L : Subfield ℝ) : HasRealizationOver p L ↔ Real.cos (2 * Real.pi / n) ∈ L := by
  constructor
  · rintro ⟨κ, _, w, hw, ⟨σ, hσ⟩, wL⟩
    -- uniqueness for this list of the vertices
    have hu : ProjectivelyUnique p := by
      obtain ⟨-, -, ι', _, p', h1, h2, h3⟩ := Solution.theorem_3_4 n hn h5 T hT
      have i1 : Function.Injective p := hp.2.injective
      have i2 : Function.Injective p' := h2.2.injective
      let e0 : Set.range p' ≃ Set.range p := Equiv.subtypeEquivRight fun x => by rw [h1, hr]
      let e : ι' ≃ ι := (Equiv.ofInjective p' i2).trans (e0.trans (Equiv.ofInjective p i1).symm)
      have he : ∀ i, p (e i) = p' i := fun i => by
        have := (Equiv.ofInjective p i1).apply_symm_apply (e0 (Equiv.ofInjective p' i2 i))
        exact congrArg Subtype.val this
      refine PT4.PapLay.pu_transfer (v := p') (w := p) (σ := e) ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, ?_⟩⟩ h3
      rw [he, one_smul]; rfl
    obtain ⟨g, k, hk⟩ := hu κ w hw σ hσ
    choose q hq using fun j : ℕ => (show pair (vertex ((j : ℕ) : ZMod n)) 0 ∈ Set.range p by rw [hr]; exact Or.inl ⟨_, rfl⟩)
    let x : ℕ → ℝ × (Fin 4 → ℝ) := fun j => (1, w (σ (q j)))
    let l : ℕ → ℝ := fun j => k (q j)
    have l0 : ∀ j, l j ≠ 0 := fun j => (hk (q j)).1.ne'
    have hx : ∀ j, g (pv n j) = l j • x j := fun j => by
      have := (hk (q j)).2; rw [hq j] at this; exact this
    have xL : ∀ j, (x j).1 ∈ L ∧ ∀ m, (x j).2 m ∈ L := fun j => ⟨L.one_mem, fun m => wL _ _⟩
    have li : LinearIndependent ℝ fun j : Fin 3 => x j := by
      have l1 : LinearIndependent ℝ fun j : Fin 3 => g (pv n j) := (pv_indep hn).map' g.toLinearMap g.ker
      have l2 := l1.units_smul fun j => (Units.mk0 (l j) (l0 j))⁻¹
      convert l2 using 1
      funext j
      have aux : ∀ u : ℝˣ, (u : ℝ) = l j → x j = u⁻¹ • g (pv n j) := fun u hu => by
        rw [hx, ← hu, ← Units.smul_def, inv_smul_smul]
      exact aux _ rfl
    set m := 1 + 2 * c n with hm
    obtain ⟨c0, c1⟩ := c_bounds hn
    have m0 : m ≠ 0 := by positivity
    have r3 := pv_rec hn 0 (by omega)
    have r4 := pv_rec hn 1 (by omega)
    simp only [Nat.zero_add] at r3
    norm_num at r4
    have e3 : l 3 • x 3 = l 0 • x 0 - m • l 1 • x 1 + m • l 2 • x 2 := by
      rw [← hx, r3, map_add, map_sub, map_smul, map_smul, hx, hx, hx]
    have e4 : l 4 • x 4 = l 1 • x 1 - m • l 2 • x 2 + m • l 3 • x 3 := by
      rw [← hx, r4, map_add, map_sub, map_smul, map_smul, hx, hx, hx]
    have s3 : x 3 = ∑ j : Fin 3, (![l 0 / l 3, -(m * l 1 / l 3), m * l 2 / l 3] : Fin 3 → ℝ) j • x j := by
      have : x 3 = (l 3)⁻¹ • (l 3 • x 3) := by rw [smul_smul, inv_mul_cancel₀ (l0 3), one_smul]
      rw [this, e3, Fin.sum_univ_three]
      show _ = (l 0 / l 3) • x 0 + (-(m * l 1 / l 3)) • x 1 + (m * l 2 / l 3) • x 2
      module
    have s4 : x 4 = ∑ j : Fin 3, (![m * l 0 / l 4, (1 - m * m) * l 1 / l 4, (m * m - m) * l 2 / l 4] : Fin 3 → ℝ) j • x j := by
      have : x 4 = (l 4)⁻¹ • (l 4 • x 4) := by rw [smul_smul, inv_mul_cancel₀ (l0 4), one_smul]
      rw [this, e4, e3, Fin.sum_univ_three]
      show _ = (m * l 0 / l 4) • x 0 + ((1 - m * m) * l 1 / l 4) • x 1 + ((m * m - m) * l 2 / l 4) • x 2
      module
    have A0 : l 0 / l 3 ∈ L := coord_mem L li (fun j => xL j) (xL 3) s3 0
    have A2 : m * l 2 / l 3 ∈ L := coord_mem L li (fun j => xL j) (xL 3) s3 2
    have B0 : m * l 0 / l 4 ∈ L := coord_mem L li (fun j => xL j) (xL 4) s4 0
    have B2 : (m * m - m) * l 2 / l 4 ∈ L := coord_mem L li (fun j => xL j) (xL 4) s4 2
    have cr : 1 - (l 0 / l 3) * ((m * m - m) * l 2 / l 4) / ((m * l 2 / l 3) * (m * l 0 / l 4)) = 1 / m := by
      have := l0 0; have := l0 2; have := l0 3; have := l0 4
      field_simp; ring
    have mL : m ∈ L := by
      have h1 : 1 / m ∈ L := by rw [← cr]; exact L.sub_mem L.one_mem (L.div_mem (L.mul_mem A0 B2) (L.mul_mem A2 B0))
      have := L.div_mem L.one_mem h1
      rwa [one_div_one_div] at this
    have two : (2 : ℝ) ∈ L := ofNat_mem L 2
    have : c n = (m - 1) / 2 := by rw [hm]; ring
    show c n ∈ L
    rw [this]; exact L.div_mem (L.sub_mem mL L.one_mem) two
  · intro hc
    have pj := scl_proj hn p
    refine ⟨ι, inferInstance, fun i => scl n (p i), PT4.Face.proj_polytope hp pj, ⟨_, PT4.PapLay.proj_comb pj⟩, fun i j => ?_⟩
    exact scl_mem hn L hc T (p i) (by rw [← hr]; exact ⟨i, rfl⟩) j

end

end UniquePolytopes.Strength

#print axioms UniquePolytopes.Strength.least_field_PnT
