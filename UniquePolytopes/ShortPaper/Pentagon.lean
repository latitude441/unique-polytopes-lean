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
# The small example of the introduction: a pentagon whose sides are parallel to its diagonals

A convex pentagon `α_0, ..., α_4`, in the cyclic order, such that each side `α_i α_(i+1)` is parallel to the diagonal `α_(i-1) α_(i+2)`, is an affine image of the regular pentagon.
-/

namespace UniquePolytopes.ShortPaper.Pentagon

open Real

/-- the determinant of two vectors of the plane -/
def cr (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- `a_0, ..., a_4` are the vertices of a convex pentagon in their cyclic order: for each side `a_i a_(i+1)` the three other points are strictly on one side of its line, and this is the same side (left or right) for all five -/
def ConvexPentagon (a : ZMod 5 → ℝ × ℝ) : Prop := ∃ σ : ℝ, ∀ i j, j ≠ i → j ≠ i + 1 → 0 < σ * cr (a (i + 1) - a i) (a j - a i)

/-- the vertices of the regular pentagon -/
noncomputable def reg (k : ZMod 5) : ℝ × ℝ := (cos (2 * π * k.val / 5), sin (2 * π * k.val / 5))

theorem cos_one : cos (2 * π / 5) = (√5 - 1) / 4 := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  linear_combination this / 8

theorem cos_two : cos (4 * π / 5) = (-√5 - 1) / 4 := by
  rw [show 4 * π / 5 = 2 * (2 * π / 5) by ring, cos_two_mul, cos_one]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  linear_combination this / 8

theorem par_iff {e x : ℝ × ℝ} (he : e ≠ 0) (h : cr e x = 0) : ∃ κ : ℝ, x = κ • e := by
  have h1 : e.1 * x.2 = e.2 * x.1 := sub_eq_zero.mp h
  by_cases h0 : e.1 = 0
  · have h2 : e.2 ≠ 0 := fun h2 => he (Prod.ext h0 h2)
    refine ⟨x.2 / e.2, Prod.ext ?_ ?_⟩
    · have : x.1 = 0 := by
        rw [h0, zero_mul] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left h2
      simp [this, h0]
    · simp [h2]
  · refine ⟨x.1 / e.1, Prod.ext (by simp [h0]) ?_⟩
    simp only [Prod.smul_snd, smul_eq_mul]
    field_simp
    linarith

/-- the equation for the factor: its two roots are the factors of the regular pentagon and of the pentagram -/
theorem roots (κ : ℝ) : κ ^ 2 + κ = 1 ↔ κ = 2 * cos (2 * π / 5) ∨ κ = 2 * cos (4 * π / 5) := by
  rw [cos_one, cos_two]
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  constructor
  · intro h
    have : (κ - (√5 - 1) / 2) * (κ - (-√5 - 1) / 2) = 0 := by linear_combination h - h5 / 4
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> linear_combination h5 / 4

/-- the differences of a closed pentagon with the parallels and the convexity: `e_2 = -e_0 + κ e_1` and `e_3 = -κ e_0 - κ e_1` with `κ = 2 cos(2π/5)` -/
theorem edges {a : ZMod 5 → ℝ × ℝ} (hc : ConvexPentagon a) (hp : ∀ i, cr (a (i + 1) - a i) (a (i + 2) - a (i - 1)) = 0) :
    cr (a 1 - a 0) (a 2 - a 1) ≠ 0 ∧ a 3 - a 2 = -(a 1 - a 0) + (2 * cos (2 * π / 5)) • (a 2 - a 1) ∧
      a 4 - a 3 = -(2 * cos (2 * π / 5)) • (a 1 - a 0) - (2 * cos (2 * π / 5)) • (a 2 - a 1) := by
  obtain ⟨σ, hc⟩ := hc
  have c0 : 0 < σ * cr (a 1 - a 0) (a 2 - a 0) := hc 0 2 (by decide) (by decide)
  have c4 : 0 < σ * cr (a 0 - a 4) (a 2 - a 4) := hc 4 2 (by decide) (by decide)
  have c2 : 0 < σ * cr (a 3 - a 2) (a 0 - a 2) := hc 2 0 (by decide) (by decide)
  have c1 : 0 < σ * cr (a 2 - a 1) (a 0 - a 1) := hc 1 0 (by decide) (by decide)
  have ne : ∀ {e x : ℝ × ℝ}, 0 < σ * cr e x → e ≠ 0 := by rintro e x h rfl; simp [cr] at h
  obtain ⟨k0, h0⟩ := par_iff (ne c0) (show cr (a 1 - a 0) (a 2 - a 4) = 0 from hp 0)
  obtain ⟨k1, h1⟩ := par_iff (ne c1) (show cr (a 2 - a 1) (a 3 - a 0) = 0 from hp 1)
  obtain ⟨k2, h2⟩ := par_iff (ne c2) (show cr (a 3 - a 2) (a 4 - a 1) = 0 from hp 2)
  obtain ⟨k4, h4⟩ := par_iff (ne c4) (show cr (a 0 - a 4) (a 1 - a 3) = 0 from hp 4)
  have hD : 0 < σ * cr (a 1 - a 0) (a 2 - a 1) := by
    have : cr (a 1 - a 0) (a 2 - a 0) = cr (a 1 - a 0) (a 2 - a 1) := by simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
    rwa [this] at c0
  have hD0 : cr (a 1 - a 0) (a 2 - a 1) ≠ 0 := fun h => by rw [h, mul_zero] at hD; exact lt_irrefl _ hD
  -- independence of `e_0` and `e_1`
  have ind : ∀ x y : ℝ, x • (a 1 - a 0) + y • (a 2 - a 1) = 0 → x = 0 ∧ y = 0 := fun x y h => by
    have g1 : x * (a 1 - a 0).1 + y * (a 2 - a 1).1 = 0 := congrArg Prod.fst h
    have g2 : x * (a 1 - a 0).2 + y * (a 2 - a 1).2 = 0 := congrArg Prod.snd h
    constructor
    · refine (mul_eq_zero.mp (?_ : x * cr (a 1 - a 0) (a 2 - a 1) = 0)).resolve_right hD0
      simp only [cr]; linear_combination (a 2 - a 1).2 * g1 - (a 2 - a 1).1 * g2
    · refine (mul_eq_zero.mp (?_ : y * cr (a 1 - a 0) (a 2 - a 1) = 0)).resolve_right hD0
      simp only [cr]; linear_combination (a 1 - a 0).1 * g2 - (a 1 - a 0).2 * g1
  -- `e_2`, `e_4`, `e_3` in this basis; `k_i - 1` is the printed factor
  have e2 : a 3 - a 2 = -(a 1 - a 0) + (k1 - 1) • (a 2 - a 1) := by
    rw [sub_smul, ← h1]; module
  have e4 : a 0 - a 4 = (k0 - 1) • (a 1 - a 0) - (a 2 - a 1) := by
    rw [sub_smul, ← h0]; module
  have e3 : a 4 - a 3 = -(k0 - 1) • (a 1 - a 0) - (k1 - 1) • (a 2 - a 1) := by
    have : a 4 - a 3 = -(a 1 - a 0) - (a 2 - a 1) - (a 3 - a 2) - (a 0 - a 4) := by module
    rw [this, e2, e4]; module
  have r2 : ((k2 - 1) - (k0 - 1)) • (a 1 - a 0) + (1 - (k1 - 1) - (k2 - 1) * (k1 - 1)) • (a 2 - a 1) = 0 := by
    have : (a 2 - a 1) + (a 4 - a 3) = (k2 - 1) • (a 3 - a 2) := by rw [sub_smul, ← h2]; module
    rw [e2, e3] at this
    rw [← sub_eq_zero] at this
    rw [← this]; module
  have r4 : (1 - (k0 - 1) - (k4 - 1) * (k0 - 1)) • (a 1 - a 0) + ((k4 - 1) - (k1 - 1)) • (a 2 - a 1) = 0 := by
    have : (a 4 - a 3) + (a 1 - a 0) = (k4 - 1) • (a 0 - a 4) := by rw [sub_smul, ← h4]; module
    rw [e4, e3] at this
    rw [← sub_eq_zero] at this
    rw [← this]; module
  obtain ⟨p1, p2⟩ := ind _ _ r2
  obtain ⟨p3, p4⟩ := ind _ _ r4
  have q1 : k0 = k1 := by
    have : k2 = k0 := by linarith
    have : k4 = k1 := by linarith
    subst_vars
    nlinarith
  have q2 : (k0 - 1) ^ 2 + (k0 - 1) = 1 := by
    have : k2 = k0 := by linarith
    subst this; subst q1; linarith
  have pos : 0 < k0 := by
    have h : cr (a 0 - a 4) (a 2 - a 4) = k0 * cr (a 1 - a 0) (a 2 - a 1) := by
      rw [e4, h0]; simp only [cr, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [h, ← mul_assoc, mul_comm σ, mul_assoc] at c4
    exact (mul_pos_iff_of_pos_right hD).mp c4
  have q3 : k0 - 1 = 2 * cos (2 * π / 5) := by
    rcases (roots _).mp q2 with h | h
    · exact h
    · exfalso
      rw [cos_two] at h
      have : (1 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
  rw [← q1, q3] at e2 e3
  exact ⟨hD0, e2, e3⟩

theorem reg_vals : reg 0 = (1, 0) ∧ reg 1 = (cos (2 * π / 5), sin (2 * π / 5)) ∧ reg 2 = (cos (4 * π / 5), sin (4 * π / 5)) ∧
    reg 3 = (cos (4 * π / 5), -sin (4 * π / 5)) ∧ reg 4 = (cos (2 * π / 5), -sin (2 * π / 5)) := by
  have v0 : (0 : ZMod 5).val = 0 := rfl
  have v1 : (1 : ZMod 5).val = 1 := rfl
  have v2 : (2 : ZMod 5).val = 2 := rfl
  have v3 : (3 : ZMod 5).val = 3 := rfl
  have v4 : (4 : ZMod 5).val = 4 := rfl
  refine ⟨by simp [reg, v0], by simp [reg, v1], ?_, ?_, ?_⟩
  · rw [reg, v2]; congr 2 <;> push_cast <;> ring
  · rw [reg, v3, show 2 * π * ((3 : ℕ) : ℝ) / 5 = 2 * π - 4 * π / 5 by push_cast; ring, cos_two_pi_sub, sin_two_pi_sub]
  · rw [reg, v4, show 2 * π * ((4 : ℕ) : ℝ) / 5 = 2 * π - 2 * π / 5 by push_cast; ring, cos_two_pi_sub, sin_two_pi_sub]

/-- **The small example of the introduction of the short paper.** Let `α_0, ..., α_4` be the vertices of a convex pentagon in their cyclic order, and let each side `α_i α_(i+1)` be parallel to the diagonal `α_(i-1) α_(i+2)`. Then the pentagon is an affine image of the regular
pentagon: an affine bijection of the plane carries the vertex `(cos(2πk/5), sin(2πk/5))` to `α_k` for each `k`.
HAND PROOF. Let `e_i = α_(i+1) - α_i`. The parallels give `e_(i-1) + e_(i+1) = κ_i e_i`. As the sum of the `e_i` is 0, in the basis `e_0, e_1` we have `e_4 = κ_0 e_0 - e_1`, `e_2 = -e_0 + κ_1 e_1`, `e_3 = -κ_0 e_0 - κ_1 e_1`. The relation for `i = 2` gives `κ_2 = κ_0` and `1 - κ_1 = κ_0 κ_1`, and
the relation for `i = 4` gives `κ_4 = κ_1` and `1 - κ_0 = κ_0 κ_1`. So `κ_0 = κ_1 = κ` with `κ² + κ = 1`, and `κ` is `2cos(2π/5)` or `2cos(4π/5)` (`roots`). The point `α_2` and the point `α_1` are on the same side of the line `α_4 α_0`, and `α_2 - α_4 = (1 + κ) e_0`, so `1 + κ > 0`. This excludes the second root. Hence
`e_0, e_1` determine all `e_i` by formulas that depend on `κ` only (`edges`), and the same formulas hold for the regular pentagon. The affine map with `ρ_0 ↦ α_0` that carries the first two edges of the regular pentagon to `e_0, e_1` carries each vertex to the vertex.
FIDELITY. The printed claim. "Convex pentagon in the cyclic order" is `ConvexPentagon`: at each side the three other vertices are strictly on one side of the line, the same side for all. "Parallel" is the vanishing of the determinant; the sides are not 0. The factor and the other root, which belongs to the star pentagon, are in
`edges` and `roots`. That the star pentagon itself satisfies the parallels is not stated. No other difference. -/
theorem affine_regular {a : ZMod 5 → ℝ × ℝ} (hc : ConvexPentagon a) (hp : ∀ i, cr (a (i + 1) - a i) (a (i + 2) - a (i - 1)) = 0) :
    ∃ T : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), ∀ k, T (reg k) = a k := by
  obtain ⟨hD, e2, e3⟩ := edges hc hp
  obtain ⟨r0, r1, r2, r3, r4⟩ := reg_vals
  set c := cos (2 * π / 5) with hcdef
  set s := sin (2 * π / 5) with hsdef
  have hc2 : cos (4 * π / 5) = 2 * c ^ 2 - 1 := by rw [show 4 * π / 5 = 2 * (2 * π / 5) by ring, cos_two_mul]
  have hs2 : sin (4 * π / 5) = 2 * s * c := by rw [show 4 * π / 5 = 2 * (2 * π / 5) by ring, sin_two_mul]
  rw [hc2, hs2] at r2 r3
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hq : 4 * c ^ 2 + 2 * c = 1 := by have := (roots (2 * c)).mpr (Or.inl rfl); linear_combination this
  have hs : 0 < s := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hc0 : 0 < c := by
    rw [hcdef, cos_one]
    have : (1 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hc1 : c < 1 / 2 := by nlinarith
  -- the determinant of the first two edges of the regular pentagon
  set d : ℝ := cr ((c, s) - (1, 0)) ((2 * c ^ 2 - 1, 2 * s * c) - (c, s)) with hd
  have hd' : d = s * (2 - 2 * c) := by
    simp only [hd, cr, Prod.mk_sub_mk]; linear_combination (0 : ℝ) * hq
  have hd0 : d ≠ 0 := by rw [hd']; exact (mul_pos hs (by linarith)).ne'
  -- the linear map with `ρ_1 - ρ_0 ↦ e_0`, `ρ_2 - ρ_1 ↦ e_1`
  set u := a 1 - a 0 with hu
  set v := a 2 - a 1 with hv
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun x => (cr x ((2 * c ^ 2 - 1, 2 * s * c) - (c, s)) / d) • u + (cr ((c, s) - (1, 0)) x / d) • v
      map_add' := fun x y => by simp only [cr, Prod.fst_add, Prod.snd_add]; module
      map_smul' := fun t x => by simp only [cr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; module }
  have hL : ∀ x, L x = (cr x ((2 * c ^ 2 - 1, 2 * s * c) - (c, s)) / d) • u + (cr ((c, s) - (1, 0)) x / d) • v := fun _ => rfl
  have cself : ∀ x, cr x x = 0 := fun x => by simp only [cr]; ring
  have L0 : L ((c, s) - (1, 0)) = u := by rw [hL, ← hd, div_self hd0, cself, zero_div, one_smul, zero_smul, add_zero]
  have L1 : L ((2 * c ^ 2 - 1, 2 * s * c) - (c, s)) = v := by rw [hL, ← hd, div_self hd0, cself, zero_div, one_smul, zero_smul, zero_add]
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [hL] at hx
    set p := cr x ((2 * c ^ 2 - 1, 2 * s * c) - (c, s)) / d with hp'
    set q := cr ((c, s) - (1, 0)) x / d with hq'
    have g1 : p * u.1 + q * v.1 = 0 := congrArg Prod.fst hx
    have g2 : p * u.2 + q * v.2 = 0 := congrArg Prod.snd hx
    have p0 : p = 0 := (mul_eq_zero.mp (show p * cr u v = 0 by simp only [cr]; linear_combination v.2 * g1 - v.1 * g2)).resolve_right hD
    have q0 : q = 0 := (mul_eq_zero.mp (show q * cr u v = 0 by simp only [cr]; linear_combination u.1 * g2 - u.2 * g1)).resolve_right hD
    have k1 := (div_eq_zero_iff.mp p0).resolve_right hd0
    have k2 := (div_eq_zero_iff.mp q0).resolve_right hd0
    simp only [cr, Prod.mk_sub_mk] at k1 k2
    have hd2 := hd'
    simp only [hd, cr, Prod.mk_sub_mk] at hd2
    refine Prod.ext ((mul_eq_zero.mp (?_ : x.1 * d = 0)).resolve_right hd0) ((mul_eq_zero.mp (?_ : x.2 * d = 0)).resolve_right hd0)
    · simp only [hd, cr, Prod.mk_sub_mk]; linear_combination (c - 1) * k1 + (2 * c ^ 2 - 1 - c) * k2
    · simp only [hd, cr, Prod.mk_sub_mk]; linear_combination (s - 0) * k1 + (2 * s * c - s) * k2
  let Le : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := LinearEquiv.ofInjectiveEndo L hinj
  have hLe : ∀ x, Le x = L x := fun _ => rfl
  let T : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) := (AffineEquiv.constVAdd ℝ (ℝ × ℝ) (-((1 : ℝ), (0 : ℝ)))).trans (Le.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (ℝ × ℝ) (a 0)))
  have hT : ∀ x, T x = a 0 + L (x - (1, 0)) := fun x => by
    change a 0 +ᵥ Le (-((1 : ℝ), (0 : ℝ)) +ᵥ x) = _
    rw [hLe, vadd_eq_add, vadd_eq_add, neg_add_eq_sub]
  have t0 : T (reg 0) = a 0 := by rw [hT, r0, sub_self, map_zero, add_zero]
  have t1 : T (reg 1) = a 1 := by rw [hT, r1, L0, hu]; abel
  have t2 : T (reg 2) = a 2 := by
    rw [hT, r2, show ((2 * c ^ 2 - 1, 2 * s * c) : ℝ × ℝ) - (1, 0) = ((c, s) - (1, 0)) + ((2 * c ^ 2 - 1, 2 * s * c) - (c, s)) by abel, map_add, L0, L1, hu, hv]; abel
  have t3 : T (reg 3) = a 3 := by
    have : reg 3 - (1, 0) = (2 * c) • ((2 * c ^ 2 - 1, 2 * s * c) - (c, s)) + ((2 * c ^ 2 - 1, 2 * s * c) - (c, s)) := by
      rw [r3]
      refine Prod.ext ?_ ?_
      · change 2 * c ^ 2 - 1 - 1 = 2 * c * (2 * c ^ 2 - 1 - c) + (2 * c ^ 2 - 1 - c); linear_combination (1 - c) * hq
      · change -(2 * s * c) - 0 = 2 * c * (2 * s * c - s) + (2 * s * c - s); linear_combination -s * hq
    rw [hT, this, map_add, map_smul, L1]
    have h : a 3 = a 2 + (a 3 - a 2) := by abel
    rw [h, e2, hu, hv]; module
  have t4 : T (reg 4) = a 4 := by
    have h1 : reg 4 - (1, 0) = -(2 * c) • ((c, s) - (1, 0)) + ((2 * c ^ 2 - 1, 2 * s * c) - (c, s)) := by
      rw [r4]
      refine Prod.ext ?_ ?_
      · change c - 1 = -(2 * c) * (c - 1) + (2 * c ^ 2 - 1 - c); ring
      · change -s - 0 = -(2 * c) * (s - 0) + (2 * s * c - s); ring
    rw [hT, h1, map_add, map_smul, L0, L1]
    have h : a 4 = a 2 + (a 3 - a 2) + (a 4 - a 3) := by abel
    rw [h, e2, e3, hu, hv]; module
  refine ⟨T, fun k => ?_⟩
  fin_cases k
  · exact t0
  · exact t1
  · exact t2
  · exact t3
  · exact t4

end UniquePolytopes.ShortPaper.Pentagon
