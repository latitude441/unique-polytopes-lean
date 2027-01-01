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
# The points of the recurrence `e_{i-1} + e_{i+1} = κ e_i` lie on a conic

SOURCE. "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", Section 1 ("The idea": "In general the points of such a sequence lie on an
ellipse if |κ| < 2, on a parabola if κ = 2, and on a hyperbola if κ > 2") and Question 5 of Section 13. Also the two values of κ in "The idea": the points (k, k^2) have κ = 2 and
the regular n-gon has κ = 2 cos(2π/n).

HAND PROOF. Let `α_0, …, α_N` be points of the plane, `e_i = α_{i+1} - α_i`, let `e_0, e_1` be independent and `e_i + e_{i+2} = κ e_{i+1}` whenever the three edges exist. The recurrence reads
`α_{i+3} = α_{i+2} + κ (α_{i+2} - α_{i+1}) - (α_{i+1} - α_i)`. The coefficients on the right have the sum 1, so an affine map carries a solution to a solution. Two solutions with the same first three
points are equal. So it is enough to have, for each κ, one solution `q_i` on a standard conic whose first three points are not on a line: the affine bijection that carries
`q_0, q_1, q_2` to `α_0, α_1, α_2` then carries `q_i` to `α_i` for all `i ≤ N`, and it carries the standard conic to a conic of the same kind.
(1) `|κ| < 2`: put `κ = 2 cos θ` with `0 < θ < π` and `q_i = (cos iθ, sin iθ)`, on the circle. The recurrence is `cos(x-θ) + cos(x+θ) = 2 cos θ cos x` and the same for the sine, and the
determinant of the first three points is `2 sin θ (1 - cos θ) > 0`.
(2) `κ = 2`: `q_i = (i, i^2)`, with the determinant 2.
(3) `κ > 2`: let `λ > 1` be the larger root of `λ^2 - κ λ + 1 = 0` and `μ = 1/λ`. Then `λ + μ = κ`, and `q_i = (λ^i, μ^i)` is on `x y = 1`; the determinant is `(λ-1)(μ-1)(μ-λ) ≠ 0`.

FIDELITY. The sequence is a finite chain `α_0, …, α_N` (the paper uses open chains and closed polygons; a closed polygon is the case of a periodic sequence and every N). An ellipse, a parabola and a hyperbola are the images of
the circle `x^2 + y^2 = 1`, of `y = x^2` and of `x y = 1` under an affine bijection of the plane. The independence of the first two edges is what convexity gives in the paper; without it all points are on one line.
No cited hypothesis. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* recurrence_conic : SAME.
* recurrence_parabola_polygon : WEAKER: it has both values of κ, but not that closing up after n steps and further caps force these values. The theorems of `KappaForced` state this.
-/

namespace UniquePolytopes.Conics

/-- an ellipse: an affine image of the unit circle -/
def IsEllipse (C : Set (ℝ × ℝ)) : Prop := ∃ γ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), C = γ '' {q | q.1 ^ 2 + q.2 ^ 2 = 1}

/-- a parabola: an affine image of `y = x ^ 2` -/
def IsParabola (C : Set (ℝ × ℝ)) : Prop := ∃ γ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), C = γ '' {q | q.2 = q.1 ^ 2}

/-- a hyperbola: an affine image of `x y = 1` -/
def IsHyperbola (C : Set (ℝ × ℝ)) : Prop := ∃ γ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), C = γ '' {q | q.1 * q.2 = 1}

/-- the recurrence `e_{i-1} + e_{i+1} = κ e_i` for the edges `e_i = α_{i+1} - α_i` of the chain `α_0, …, α_N` -/
def Recurrence (κ : ℝ) (N : ℕ) (α : ℕ → ℝ × ℝ) : Prop :=
  ∀ i, i + 3 ≤ N → (α (i + 1) - α i) + (α (i + 3) - α (i + 2)) = κ • (α (i + 2) - α (i + 1))

/-- the determinant of the triangle `p, q, r` -/
def tri (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- the affine bijection that carries the standard triangle to a given triangle -/
theorem frame (p q r : ℝ × ℝ) (h : tri p q r ≠ 0) : ∃ γ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), ∀ s, γ s = p + s.1 • (q - p) + s.2 • (r - p) := by
  let D := tri p q r
  have hD : D ≠ 0 := h
  let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := LinearEquiv.ofLinearMap
    ((LinearMap.toSpanSingleton ℝ (ℝ × ℝ) (q - p)).comp (LinearMap.fst ℝ ℝ ℝ) + (LinearMap.toSpanSingleton ℝ (ℝ × ℝ) (r - p)).comp (LinearMap.snd ℝ ℝ ℝ))
    (((D⁻¹ * (r.2 - p.2)) • LinearMap.fst ℝ ℝ ℝ - (D⁻¹ * (r.1 - p.1)) • LinearMap.snd ℝ ℝ ℝ).prod
      ((D⁻¹ * (q.1 - p.1)) • LinearMap.snd ℝ ℝ ℝ - (D⁻¹ * (q.2 - p.2)) • LinearMap.fst ℝ ℝ ℝ))
    (by
      refine LinearMap.ext fun s => Prod.ext ?_ ?_ <;> simp <;> field_simp <;> simp only [D, tri] <;> ring)
    (by
      refine LinearMap.ext fun s => Prod.ext ?_ ?_ <;> simp <;> field_simp <;> simp only [D, tri] <;> ring)
  refine ⟨L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (ℝ × ℝ) p), fun s => ?_⟩
  simp [L, add_assoc]

/-- a triangle is carried to a triangle by an affine bijection -/
theorem move {p q r p' q' r' : ℝ × ℝ} (h : tri p q r ≠ 0) (h' : tri p' q' r' ≠ 0) :
    ∃ γ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), γ p = p' ∧ γ q = q' ∧ γ r = r' := by
  obtain ⟨f, hf⟩ := frame p q r h
  obtain ⟨g, hg⟩ := frame p' q' r' h'
  have e0 : f.symm p = (0, 0) := by rw [AffineEquiv.symm_apply_eq, hf]; simp
  have e1 : f.symm q = (1, 0) := by rw [AffineEquiv.symm_apply_eq, hf]; simp
  have e2 : f.symm r = (0, 1) := by rw [AffineEquiv.symm_apply_eq, hf]; simp
  exact ⟨f.symm.trans g, by simp [e0, hg], by simp [e1, hg], by simp [e2, hg]⟩

/-- the recurrence, solved for the last point -/
theorem Recurrence.next {κ : ℝ} {N : ℕ} {α : ℕ → ℝ × ℝ} (h : Recurrence κ N α) {i : ℕ} (hi : i + 3 ≤ N) :
    α (i + 3) = α (i + 2) + κ • (α (i + 2) - α (i + 1)) - (α (i + 1) - α i) := by
  rw [← h i hi]; abel

/-- an affine bijection that is right on the first three points is right on the whole chain -/
theorem transport {κ : ℝ} {N : ℕ} {α q : ℕ → ℝ × ℝ} (hα : Recurrence κ N α) (hq : Recurrence κ N q) (ha : tri (α 0) (α 1) (α 2) ≠ 0) (hb : tri (q 0) (q 1) (q 2) ≠ 0) :
    ∃ γ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), ∀ i ≤ N, α i = γ (q i) := by
  obtain ⟨γ, h0, h1, h2⟩ := move hb ha
  refine ⟨γ, fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    match i, ih, hi with
    | 0, _, _ => exact h0.symm
    | 1, _, _ => exact h1.symm
    | 2, _, _ => exact h2.symm
    | i + 3, ih, hi =>
      have k' : ∀ x y : ℝ × ℝ, γ (x + y) = γ x + γ.linear y := fun x y => by
        have := γ.map_vadd x y
        simp only [vadd_eq_add] at this
        rw [add_comm x y, this, add_comm]
      have k : ∀ x y : ℝ × ℝ, γ x - γ y = γ.linear (x - y) := fun x y => by
        have := k' y (x - y)
        rw [add_sub_cancel] at this
        rw [this, add_sub_cancel_left]
      rw [hα.next hi, hq.next hi, ih i (by omega) (by omega), ih (i + 1) (by omega) (by omega), ih (i + 2) (by omega) (by omega), k, k, add_sub_assoc, add_sub_assoc, k']
      simp only [map_sub, map_smul]

/-- **The conics of the recurrence.** The points of a chain with `e_{i-1} + e_{i+1} = κ e_i`, whose first two edges are independent, lie on an ellipse if `|κ| < 2`, on a parabola if `κ = 2`
and on a hyperbola if `κ > 2`. -/
theorem recurrence_conic (κ : ℝ) (N : ℕ) (α : ℕ → ℝ × ℝ) (h : Recurrence κ N α)
    (ind : LinearIndependent ℝ ![α 1 - α 0, α 2 - α 1]) :
    (|κ| < 2 → ∃ C, IsEllipse C ∧ ∀ i ≤ N, α i ∈ C) ∧
    (κ = 2 → ∃ C, IsParabola C ∧ ∀ i ≤ N, α i ∈ C) ∧
    (2 < κ → ∃ C, IsHyperbola C ∧ ∀ i ≤ N, α i ∈ C) := by
  have ha : tri (α 0) (α 1) (α 2) ≠ 0 := by
    intro h0
    rw [LinearIndependent.pair_iff] at ind
    simp only [tri] at h0
    have k1 := ind ((α 2).1 - (α 1).1) (-((α 1).1 - (α 0).1)) (by
      refine Prod.ext ?_ ?_ <;> simp
      · ring
      · linear_combination -h0)
    have k2 := ind ((α 2).2 - (α 1).2) (-((α 1).2 - (α 0).2)) (by
      refine Prod.ext ?_ ?_ <;> simp
      · linear_combination h0
      · ring)
    have k3 := ind 1 0 (by
      refine Prod.ext ?_ ?_ <;> simp
      · linarith [k1.2]
      · linarith [k2.2])
    exact one_ne_zero k3.1
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨l1, l2⟩ := abs_lt.1 hk
    let θ := Real.arccos (κ / 2)
    have c : Real.cos θ = κ / 2 := Real.cos_arccos (by linarith) (by linarith)
    have s : 0 < Real.sin θ := by
      rw [Real.sin_arccos]; exact Real.sqrt_pos.2 (by nlinarith)
    let q : ℕ → ℝ × ℝ := fun i => (Real.cos (i * θ), Real.sin (i * θ))
    have hq : Recurrence κ N q := by
      intro i _
      have hκ : κ = 2 * Real.cos θ := by linarith
      have e1 : ((i : ℝ) * θ) = ((i : ℝ) + 1) * θ - θ := by ring
      have e2 : (((i : ℝ) + 2) * θ) = ((i : ℝ) + 1) * θ + θ := by ring
      have e3 : (((i : ℝ) + 3) * θ) = ((i : ℝ) + 1) * θ + θ + θ := by ring
      refine Prod.ext ?_ ?_
      · simp only [q, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
        push_cast
        rw [e3, e2, e1, hκ]
        simp only [Real.cos_add, Real.cos_sub, Real.sin_add]
        linear_combination (-Real.cos ((↑i + 1) * θ)) * Real.sin_sq_add_cos_sq θ
      · simp only [q, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
        push_cast
        rw [e3, e2, e1, hκ]
        simp only [Real.cos_add, Real.sin_sub, Real.sin_add]
        linear_combination (-Real.sin ((↑i + 1) * θ)) * Real.sin_sq_add_cos_sq θ
    have hb : tri (q 0) (q 1) (q 2) ≠ 0 := by
      have : tri (q 0) (q 1) (q 2) = 2 * Real.sin θ * (1 - Real.cos θ) := by
        simp only [tri, q]
        push_cast
        rw [zero_mul, one_mul, Real.cos_zero, Real.sin_zero, Real.sin_two_mul, Real.cos_two_mul]
        linear_combination (-2 * Real.sin θ) * Real.sin_sq_add_cos_sq θ + 2 * Real.sin θ * Real.sin_sq_add_cos_sq θ
      rw [this]
      have : 0 < 1 - Real.cos θ := by rw [c]; linarith
      positivity
    obtain ⟨γ, hγ⟩ := transport h hq ha hb
    exact ⟨_, ⟨γ, rfl⟩, fun i hi => ⟨q i, by simp [q], (hγ i hi).symm⟩⟩
  · subst hk
    let q : ℕ → ℝ × ℝ := fun i => ((i : ℝ), (i : ℝ) ^ 2)
    have hq : Recurrence 2 N q := by
      intro i _
      refine Prod.ext ?_ ?_ <;> simp [q] <;> ring
    have hb : tri (q 0) (q 1) (q 2) ≠ 0 := by simp only [tri, q]; norm_num
    obtain ⟨γ, hγ⟩ := transport h hq ha hb
    exact ⟨_, ⟨γ, rfl⟩, fun i hi => ⟨q i, by simp [q], (hγ i hi).symm⟩⟩
  · obtain ⟨l, m, l1, ml, mk, m1⟩ : ∃ l m : ℝ, 1 < l ∧ l * m = 1 ∧ l + m = κ ∧ m < 1 := by
      have r : √(κ ^ 2 - 4) ^ 2 = κ ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
      have r0 : 0 ≤ √(κ ^ 2 - 4) := Real.sqrt_nonneg _
      have l1 : 1 < (κ + √(κ ^ 2 - 4)) / 2 := by linarith
      have ml : (κ + √(κ ^ 2 - 4)) / 2 * ((κ - √(κ ^ 2 - 4)) / 2) = 1 := by linear_combination -r / 4
      exact ⟨_, _, l1, ml, by ring, by nlinarith⟩
    let q : ℕ → ℝ × ℝ := fun i => (l ^ i, m ^ i)
    have hq : Recurrence κ N q := by
      intro i _
      refine Prod.ext ?_ ?_
      · simp only [q, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, pow_succ, ← mk]
        linear_combination (-(l ^ i) * (l - 1)) * ml
      · simp only [q, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, pow_succ, ← mk]
        linear_combination (-(m ^ i) * (m - 1)) * ml
    have hb : tri (q 0) (q 1) (q 2) ≠ 0 := by
      have : tri (q 0) (q 1) (q 2) = (l - 1) * (m - 1) * (m - l) := by
        simp only [tri, q, pow_zero, pow_one]; ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
    obtain ⟨γ, hγ⟩ := transport h hq ha hb
    exact ⟨_, ⟨γ, rfl⟩, fun i hi => ⟨q i, by show l ^ i * m ^ i = 1; rw [← mul_pow, ml, one_pow], (hγ i hi).symm⟩⟩

/-- **The two cases of the paper.** The points `(k, k^2)` satisfy the recurrence with `κ = 2`, and the vertices of the regular `n`-gon satisfy it with `κ = 2 cos (2π/n)`. -/
theorem recurrence_parabola_polygon (N : ℕ) :
    Recurrence 2 N (fun k => ((k : ℝ), (k : ℝ) ^ 2)) ∧
    ∀ n : ℕ, Recurrence (2 * Real.cos (2 * Real.pi / n)) N (fun t => (Real.cos (t * (2 * Real.pi / n)), Real.sin (t * (2 * Real.pi / n)))) := by
  refine ⟨fun i _ => Prod.ext (by simp; ring) (by simp; ring), fun n i _ => ?_⟩
  generalize 2 * Real.pi / (n : ℝ) = θ
  have e1 : ((i : ℝ) * θ) = ((i : ℝ) + 1) * θ - θ := by ring
  have e2 : (((i : ℝ) + 2) * θ) = ((i : ℝ) + 1) * θ + θ := by ring
  have e3 : (((i : ℝ) + 3) * θ) = ((i : ℝ) + 1) * θ + θ + θ := by ring
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    push_cast
    rw [e3, e2, e1]
    simp only [Real.cos_add, Real.cos_sub, Real.sin_add]
    linear_combination (-Real.cos ((↑i + 1) * θ)) * Real.sin_sq_add_cos_sq θ
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    push_cast
    rw [e3, e2, e1]
    simp only [Real.cos_add, Real.sin_sub, Real.sin_add]
    linear_combination (-Real.sin ((↑i + 1) * θ)) * Real.sin_sq_add_cos_sq θ

end UniquePolytopes.Conics

#print axioms UniquePolytopes.Conics.recurrence_conic
#print axioms UniquePolytopes.Conics.recurrence_parabola_polygon
