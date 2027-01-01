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
# The star polygons satisfy the parallel conditions, but they are not convex

SOURCE. "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", proof of Lemma 5.2: "Here convexity is needed, since the points a_{ht} of a star polygon satisfy all
conditions of Lemma 5.1. By (5.1) all other points lie on one side of the line α_0 α_1. In a regular n-gon this holds only for two neighbouring vertices." The conditions of Lemma 5.1 are, for all i:
the line α_{i-1} α_{i+2} is parallel to α_i α_{i+1}, and the line α_{i-2} α_{i+2} is parallel to α_{i-1} α_{i+1}.

HAND PROOF. Let `φ = 2π h / n` and `p_t = (cos tφ, sin tφ) = a_{ht}`. For all real x, y the chord from the angle `x - y` to the angle `x + y` is `2 sin y · (-sin x, cos x)`. For the angle `x = (i + 1/2) φ` the
chords `p_i p_{i+1}` and `p_{i-1} p_{i+2}` have `y = φ/2` and `y = 3φ/2`; for `x = i φ` the chords `p_{i-1} p_{i+1}` and `p_{i-2} p_{i+2}` have `y = φ` and `y = 2φ`. So the two directions agree. The chord is not 0 if
`sin y ≠ 0`. If `sin (k φ / 2) = 0` with `k ∈ {1,2,3,4}`, then `n` divides `k h`, so `n` divides `k` because h is prime to n; this is false for `n ≥ 5`.
For the second statement let `2 ≤ h ≤ n - 2`. The determinant of the triangle of the points with the angles `0, hθ, sθ`, `θ = 2π/n`, is `4 sin(hθ/2) sin(sθ/2) sin((s-h)θ/2)`. For `s = 1` it is negative and for `s = h + 1` it is
positive, because all angles that occur are, up to the sign, strictly between 0 and π. So the vertices `a_1` and `a_{h+1}` are strictly on different sides of the line `a_0 a_h`.

FIDELITY. `P n h t` is the point `a_{ht}` for the integer t; it depends only on t modulo n. (`star_parallel`) all conditions of Lemma 5.1, with the lines as affine subspaces, for `n ≥ 5` and h prime to n (Lemma 5.1 has n ≥ 42).
(`star_not_convex`) for `2 ≤ h ≤ n - 2` two vertices `a_1`, `a_{h+1}` of the regular n-gon are strictly on different sides of the line through `a_0` and `a_h`: two vertices of the regular n-gon that are not neighbours do
not have all other vertices on one side. No cited hypothesis. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* star_parallel : SAME.
* star_not_convex : SAME.
-/

namespace UniquePolytopes.Star

open Real
open scoped Affine

/-- the point `a_{ht} = (cos (2π h t / n), sin (2π h t / n))` -/
noncomputable def P (n : ℕ) (h t : ℤ) : ℝ × ℝ := (cos (2 * π * (h * t) / n), sin (2 * π * (h * t) / n))

/-- the point at the angle `x` -/
noncomputable def u (x : ℝ) : ℝ × ℝ := (cos x, sin x)

theorem chord (x y : ℝ) : u (x + y) - u (x - y) = (2 * sin y) • ((-sin x, cos x) : ℝ × ℝ) := by
  refine Prod.ext ?_ ?_ <;> simp [u, cos_add, cos_sub, sin_add, sin_sub] <;> ring

theorem dir_ne (x : ℝ) : ((-sin x, cos x) : ℝ × ℝ) ≠ 0 := by
  intro h
  have h1 : sin x = 0 := by simpa using congrArg Prod.fst h
  have h2 : cos x = 0 := by simpa using congrArg Prod.snd h
  have := sin_sq_add_cos_sq x
  rw [h1, h2] at this
  norm_num at this

theorem parallel {x y z : ℝ} (hy : sin y ≠ 0) (hz : sin z ≠ 0) :
    u (x - y) ≠ u (x + y) ∧ u (x - z) ≠ u (x + z) ∧ line[ℝ, u (x - y), u (x + y)] ∥ line[ℝ, u (x - z), u (x + z)] := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := chord x y
    rw [h, sub_self] at this
    exact (smul_ne_zero (mul_ne_zero two_ne_zero hy) (dir_ne x)) this.symm
  · have := chord x z
    rw [h, sub_self] at this
    exact (smul_ne_zero (mul_ne_zero two_ne_zero hz) (dir_ne x)) this.symm
  · rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair_rev, vectorSpan_pair_rev, vsub_eq_sub, vsub_eq_sub, chord, chord]
    rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (mul_ne_zero two_ne_zero hy)), Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (mul_ne_zero two_ne_zero hz))]

theorem sin_ne {n : ℕ} (hn : 5 ≤ n) {h : ℤ} (hh : IsCoprime h (n : ℤ)) (k : ℤ) (h1 : 1 ≤ k) (h4 : k ≤ 4) : sin (k * (π * h / n)) ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := sin_eq_zero_iff.1 h0
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have e : (m : ℝ) * n = k * h := by
    have : (m : ℝ) * π = k * (π * h / n) := hm
    field_simp at this
    linarith
  have e' : m * n = k * h := by exact_mod_cast e
  have d : (n : ℤ) ∣ k := hh.symm.dvd_of_dvd_mul_right ⟨m, by rw [← e']; ring⟩
  have := Int.le_of_dvd (by omega) d
  omega

/-- **The star polygons satisfy all conditions of Lemma 5.1.** -/
theorem star_parallel {n : ℕ} (hn : 5 ≤ n) {h : ℤ} (hh : IsCoprime h (n : ℤ)) (i : ℤ) :
    (P n h (i - 1) ≠ P n h (i + 2) ∧ P n h i ≠ P n h (i + 1) ∧ line[ℝ, P n h (i - 1), P n h (i + 2)] ∥ line[ℝ, P n h i, P n h (i + 1)]) ∧
    (P n h (i - 2) ≠ P n h (i + 2) ∧ P n h (i - 1) ≠ P n h (i + 1) ∧ line[ℝ, P n h (i - 2), P n h (i + 2)] ∥ line[ℝ, P n h (i - 1), P n h (i + 1)]) := by
  have s := sin_ne hn hh
  have a := parallel (x := (2 * i + 1) * (π * h / n)) (s 3 (by norm_num) (by norm_num)) (s 1 (by norm_num) (by norm_num))
  have b := parallel (x := (2 * i) * (π * h / n)) (s 4 (by norm_num) (by norm_num)) (s 2 (by norm_num) (by norm_num))
  have e : ∀ (t : ℤ) (x : ℝ), x = 2 * π * (h * t) / n → u x = P n h t := fun t x hx => by rw [hx]; rfl
  rw [e (i - 1) _ (by push_cast; ring), e (i + 2) _ (by push_cast; ring), e i _ (by push_cast; ring), e (i + 1) _ (by push_cast; ring)] at a
  rw [e (i - 2) _ (by push_cast; ring), e (i + 2) _ (by push_cast; ring), e (i - 1) _ (by push_cast; ring), e (i + 1) _ (by push_cast; ring)] at b
  exact ⟨a, b⟩

/-- the side of the point `r` of the line through `p` and `q` -/
def side (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

theorem side_eq (y z : ℝ) : side (u 0) (u (2 * y)) (u (2 * z)) = 4 * sin y * sin z * sin (z - y) := by
  simp only [side, u, cos_zero, sin_zero, sin_two_mul, cos_two_mul, sin_sub]
  have h1 := sin_sq_add_cos_sq y
  have h2 := sin_sq_add_cos_sq z
  linear_combination (4 * sin z * cos z) * h1 - (4 * sin y * cos y) * h2

/-- **The star polygons are not convex.** If `2 ≤ h ≤ n - 2`, then the vertices `a_1` and `a_{h+1}` of the regular `n`-gon lie strictly on different sides of the line through `a_0` and `a_h`. -/
theorem star_not_convex {n : ℕ} {h : ℤ} (h2 : 2 ≤ h) (hn : h + 2 ≤ n) :
    side (P n h 0) (P n h 1) (P n 1 1) < 0 ∧ 0 < side (P n h 0) (P n h 1) (P n 1 (h + 1)) := by
  have n0 : (0 : ℝ) < n := by
    have : (0 : ℤ) < n := by omega
    exact_mod_cast this
  have pos : ∀ k : ℤ, 0 < k → k < n → 0 < sin (π * k / n) := fun k k0 k1 => by
    have k0' : (0 : ℝ) < k := by exact_mod_cast k0
    have k1' : (k : ℝ) < n := by exact_mod_cast k1
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ n0]
    exact mul_lt_mul_of_pos_left k1' pi_pos
  have e0 : P n h 0 = u 0 := by simp [P, u]
  have e1 : P n h 1 = u (2 * (π * h / n)) := by simp only [P, u]; push_cast; ring_nf
  have e2 : ∀ k : ℤ, P n 1 k = u (2 * (π * k / n)) := fun k => by simp only [P, u]; push_cast; ring_nf
  have ph := pos h (by omega) (by omega)
  have p1 := pos 1 (by omega) (by omega)
  have ph1 := pos (h + 1) (by omega) (by omega)
  have pm := pos (h - 1) (by omega) (by omega)
  rw [e0, e1, e2, e2, side_eq, side_eq]
  have d1 : π * ((1 : ℤ) : ℝ) / n - π * h / n = -(π * ((h - 1 : ℤ) : ℝ) / n) := by push_cast; ring
  have d2 : π * ((h + 1 : ℤ) : ℝ) / n - π * h / n = π * ((1 : ℤ) : ℝ) / n := by push_cast; ring
  rw [d1, d2, sin_neg]
  constructor
  · have := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) ph) p1) pm
    linarith
  · exact mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) ph) ph1) p1

end UniquePolytopes.Star

#print axioms UniquePolytopes.Star.star_parallel
#print axioms UniquePolytopes.Star.star_not_convex
