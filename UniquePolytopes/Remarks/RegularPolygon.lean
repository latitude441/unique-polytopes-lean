/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PaperForms.Polygon
public import Library.Caps.Kernel
public import Library.Caps.Level
public import Library.Caps.CountCore
public import Library.FinitelyManyFacets.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Section 3: the points `v_t` are the vertices of the regular `n`-gon; Section 1: the facets of the free sum.

HAND PROOF. `regular_polygon`. The number `1 - a_t·v_i` is a positive multiple of `cos(π/n) - cos(ang(t-i) - π/n)`. So it is `≥ 0`, and it is 0 only for `i = t, t-1`. Each vector
of the plane has the form `y = s v_{t-1} + r v_t` with `s, r ≥ 0` for some `t` (`sector`: take the angle of `y`). Then `a_t·y = s + r`. If `y` is in the polygon, then `s + r ≤ 1`, so
`y` is in the hull of `0, v_{t-1}, v_t`; and 0 is in the hull of all `v_i` (apply `sector` to `-v_0`). On the line `a_t·y = 1` equality holds in all these estimates, so only
`v_{t-1}` and `v_t` have factors that are not 0. A point with `a_i·y = a_{i+1}·y = 1` is `v_i`, so `v_i` is extreme.
`free_sum_facets`. Let `b + p·y + q·z ≥ 0` at all vertices of the free sum. In the plane, `-p = s a_t + r a_{t+1}` with `s, r ≥ 0` (`sector_a`), and the value at `v_t` gives
`s + r ≤ b`. If `b = 0`, then `p = 0`, `q = 0` and the face is the whole polytope. If `b > 0`, then the form is 0 at most at two consecutive `v_i` and in the same way at two
consecutive `u_j`. So each proper face is in one of the sets `{v_{t-1}, v_t, u_{r-1}, u_r}`. Each such set is a face, by the form `1 - a_t·y - a_r·z`. No such set contains another.

FIDELITY. Printed (Section 3): "The points $v_t$ are the vertices of the regular $n$-gon $\{y:a_t\cdot y\le1\text{ for all }t\}$, and its side on the line $a_t\cdot y=1$ is
$[v_{t-1},v_t]$." Lean (`regular_polygon`, `n ≥ 7`; the paper uses `n ≥ 42`): the convex hull of the `v_t` is the polygon, its extreme points are exactly the `v_t`, the `n` points are
different, `v_t` is the point of the circle of radius `1/cos(π/n)` at the angle `2πt/n + π/n` (so the polygon is regular), and the side is the segment. As printed.
Printed (Section 1): "Let $A$ and $B$ be two $n$-gons in complementary planes of $\RR^4$ that have an interior point $o$ in common. The facets of the \emph{free sum}
$\conv(A\cup B)$ are the $n^2$ tetrahedra $\conv(e\cup f)$, where $e$ is a side of $A$ and $f$ is a side of $B$. They form a square grid on a torus." Lean (`free_sum_facets`, `n ≥ 7`):
the case in which both polygons are the REGULAR `n`-gon of Section 3 with the common centre 0. The facets are exactly the sets `tet t r`; different cells give different sets, so
there are `n²`; the four vertices are affinely independent; the facets of `(t,r)`, `(t+1,r)` and of `(t,r)`, `(t,r+1)` have a triangle in common (indices modulo `n`: the grid on
the torus). Two arbitrary `n`-gons with a common interior point are in the module `FreeSum`.

Fidelity (verdict of a reader who did not write the file): `regular_polygon` STRONGER: all printed parts, for `n ≥ 7` in place of `n ≥ 42` prime to 5. `free_sum_facets` WEAKER: only two regular `n`-gons, `n ≥ 7`,
with a common centre. Missing are arbitrary `n`-gons with any common interior point, `n = 3` to `6`, and that other pairs of tetrahedra share no triangle. The theorem `free_sum_facets_general` of
the module `FreeSum` has all of this.
-/

namespace UniquePolytopes.Text
open Matrix PT4.Cap PT4.Lnk
variable {n : ℕ}

/-- the polygon `{y : a_t · y ≤ 1 for all t}` -/
def polygon (n : ℕ) : Set (Fin 2 → ℝ) := {y | ∀ t : ZMod n, a t ⬝ᵥ y ≤ 1}

/-- the point `(cos ψ, sin ψ) / cos (π/n)` -/
noncomputable def circ (n : ℕ) (ψ : ℝ) : Fin 2 → ℝ := ![Real.cos ψ / Real.cos (th n / 2), Real.sin ψ / Real.cos (th n / 2)]

theorem circ_two_pi (ψ : ℝ) (m : ℤ) : circ n (ψ + m * (2 * Real.pi)) = circ n ψ := by
  simp only [circ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem v_int [NeZero n] (k : ℤ) : v (k : ZMod n) = circ n (k * th n + th n / 2) := by
  obtain ⟨m, hm⟩ := PT4.Cap.Level.ang_int k (k : ZMod n) rfl
  rw [← circ_two_pi (k * th n + th n / 2) m]
  show circ n (ang (k : ZMod n) + th n / 2) = _
  rw [hm]; congr 1; ring

theorem sector [NeZero n] (hn : 7 ≤ n) (y : Fin 2 → ℝ) : ∃ (t : ZMod n) (s r : ℝ), 0 ≤ s ∧ 0 ≤ r ∧ y = s • v (t - 1) + r • v t := by
  have hC := (level_pos hn).2.2.2.2
  obtain ⟨t0, t1⟩ := PT4.Cap.Cnt.th_bd hn
  have hpi := Real.pi_gt_three
  have hS : 0 < Real.sin (th n) := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith)
  obtain ⟨ρ, φ, hρ, e0, e1⟩ : ∃ ρ φ : ℝ, 0 ≤ ρ ∧ y 0 = ρ * Real.cos φ ∧ y 1 = ρ * Real.sin φ := by
    refine ⟨‖(⟨y 0, y 1⟩ : ℂ)‖, Complex.arg ⟨y 0, y 1⟩, norm_nonneg _, ?_, ?_⟩
    · exact (Complex.norm_mul_cos_arg (⟨y 0, y 1⟩ : ℂ)).symm
    · exact (Complex.norm_mul_sin_arg (⟨y 0, y 1⟩ : ℂ)).symm
  set u := φ / th n - 1 / 2 with hu
  set k := ⌊u⌋ with hk
  set f := u - k with hf
  have f0 : 0 ≤ f := by have := Int.floor_le u; linarith
  have f1 : f < 1 := by have := Int.lt_floor_add_one u; linarith
  have hφ : φ = (k * th n + th n / 2) + f * th n := by rw [hf, hu]; field_simp; ring
  refine ⟨((k + 1 : ℤ) : ZMod n), ρ * Real.cos (th n / 2) / Real.sin (th n) * Real.sin ((1 - f) * th n), ρ * Real.cos (th n / 2) / Real.sin (th n) * Real.sin (f * th n), ?_, ?_, ?_⟩
  · exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))
  · exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))
  · rw [show ((k + 1 : ℤ) : ZMod n) - 1 = ((k : ℤ) : ZMod n) by push_cast; ring, v_int, v_int]
    rw [show ((k + 1 : ℤ) : ℝ) * th n + th n / 2 = (k * th n + th n / 2) + th n by push_cast; ring]
    generalize (k : ℝ) * th n + th n / 2 = ψ at hφ ⊢
    have sq := Real.sin_sq_add_cos_sq (th n)
    funext l
    fin_cases l
    · show y 0 = _ * (Real.cos ψ / Real.cos (th n / 2)) + _ * (Real.cos (ψ + th n) / Real.cos (th n / 2))
      rw [e0, hφ, show (1 - f) * th n = th n - f * th n by ring, Real.sin_sub, Real.cos_add ψ (f * th n), Real.cos_add ψ (th n)]
      field_simp; ring
    · show y 1 = _ * (Real.sin ψ / Real.cos (th n / 2)) + _ * (Real.sin (ψ + th n) / Real.cos (th n / 2))
      rw [e1, hφ, show (1 - f) * th n = th n - f * th n by ring, Real.sin_sub, Real.sin_add ψ (f * th n), Real.sin_add ψ (th n)]
      field_simp; ring

theorem dot_le [NeZero n] (hn : 7 ≤ n) (t i : ZMod n) : a t ⬝ᵥ v i ≤ 1 ∧ (a t ⬝ᵥ v i = 1 ↔ i = t ∨ i = t - 1) := by
  have hC := (level_pos hn).2.2.2.2
  have h := PT4.Cap.Ker.A_sign hn (t - i)
  rw [PaperU.A_dot hn t i] at h
  have e : a t ⬝ᵥ v i = a t 0 * v i 0 + a t 1 * v i 1 := by simp [dotProduct, Fin.sum_univ_two]
  rw [e]
  refine ⟨by have := nonneg_of_mul_nonneg_right h.1 hC; linarith, ?_⟩
  have h2 := h.2
  rw [mul_eq_zero, or_iff_right hC.ne', sub_eq_zero, sub_eq_zero] at h2
  rw [eq_comm, h2]
  constructor
  · rintro (h | h)
    · exact .inl h.symm
    · exact .inr (by rw [← h]; ring)
  · rintro (h | h)
    · exact .inl h.symm
    · exact .inr (by rw [h]; ring)

/-- The points `v_t` are the vertices of the regular `n`-gon `{y : a_t · y ≤ 1 for all t}`, and its side on the line `a_t · y = 1` is `[v_{t-1}, v_t]`. -/
theorem regular_polygon [NeZero n] (hn : 7 ≤ n) :
    convexHull ℝ (Set.range (v : ZMod n → Fin 2 → ℝ)) = polygon n ∧ (polygon n).extremePoints ℝ = Set.range (v : ZMod n → Fin 2 → ℝ) ∧
    (∀ t : ZMod n, {y ∈ polygon n | a t ⬝ᵥ y = 1} = segment ℝ (v (t - 1)) (v t)) ∧ Function.Injective (v : ZMod n → Fin 2 → ℝ) ∧
    ∀ t : ZMod n, v t = (1 / Real.cos (Real.pi / n)) • ![Real.cos (2 * Real.pi * t.val / n + Real.pi / n), Real.sin (2 * Real.pi * t.val / n + Real.pi / n)] := by
  have dl : ∀ (t : ZMod n) (s r : ℝ) (x y : Fin 2 → ℝ), a t ⬝ᵥ (s • x + r • y) = s * (a t ⬝ᵥ x) + r * (a t ⬝ᵥ y) := fun t s r x y => by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul]; rfl
  have mem : ∀ i, v i ∈ polygon n := fun i t => (dot_le hn t i).1
  have cvx : Convex ℝ (polygon n) := by
    intro x hx y hy s r hs hr hsr t
    rw [dl]
    have h1 := mul_le_mul_of_nonneg_left (hx t) hs
    have h2 := mul_le_mul_of_nonneg_left (hy t) hr
    linarith
  have vh : ∀ i, v i ∈ convexHull ℝ (Set.range (v : ZMod n → Fin 2 → ℝ)) := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  have zero : (0 : Fin 2 → ℝ) ∈ convexHull ℝ (Set.range (v : ZMod n → Fin 2 → ℝ)) := by
    obtain ⟨t, s, r, hs, hr, h⟩ := sector hn (-v (0 : ZMod n))
    have hp : 0 < 1 + s + r := by linarith
    have := (convex_convexHull ℝ (Set.range (v : ZMod n → Fin 2 → ℝ))).sum_mem (t := Finset.univ) (w := ![1 / (1 + s + r), s / (1 + s + r), r / (1 + s + r)]) (z := ![v (0 : ZMod n), v (t - 1), v t])
      (fun l _ => by fin_cases l <;> simp <;> positivity) (by rw [Fin.sum_univ_three]; simp; field_simp) (fun l _ => by fin_cases l <;> exact vh _)
    rw [Fin.sum_univ_three] at this
    convert this using 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h' : v (0 : ZMod n) + (s • v (t - 1) + r • v t) = 0 := by rw [← h]; abel
    rw [show (1 / (1 + s + r)) • v (0 : ZMod n) + (s / (1 + s + r)) • v (t - 1) + (r / (1 + s + r)) • v t = (1 / (1 + s + r)) • (v (0 : ZMod n) + (s • v (t - 1) + r • v t)) by
      rw [smul_add, smul_add, smul_smul, smul_smul, one_div_mul_eq_div, one_div_mul_eq_div]; abel, h', smul_zero]
  have sp : ∀ t : ZMod n, a t ⬝ᵥ v (t - 1) = 1 := fun t => (dot_le hn t (t - 1)).2.2 (.inr rfl)
  have sp' : ∀ t : ZMod n, a t ⬝ᵥ v t = 1 := fun t => (dot_le hn t t).2.2 (.inl rfl)
  have hull : convexHull ℝ (Set.range (v : ZMod n → Fin 2 → ℝ)) = polygon n := by
    refine Set.Subset.antisymm (convexHull_min (by rintro _ ⟨i, rfl⟩; exact mem i) cvx) fun y hy => ?_
    obtain ⟨t, s, r, hs, hr, h⟩ := sector hn y
    have h1 : s + r ≤ 1 := by have := hy t; rw [h, dl, sp, sp'] at this; linarith
    have := (convex_convexHull ℝ (Set.range (v : ZMod n → Fin 2 → ℝ))).sum_mem (t := Finset.univ) (w := ![1 - s - r, s, r]) (z := ![0, v (t - 1), v t])
      (fun l _ => by fin_cases l <;> simp <;> linarith) (by rw [Fin.sum_univ_three]; simp; ring) (fun l _ => by fin_cases l; exacts [zero, vh _, vh _])
    rw [Fin.sum_univ_three] at this
    simpa [h] using this
  have side : ∀ t : ZMod n, {y ∈ polygon n | a t ⬝ᵥ y = 1} = segment ℝ (v (t - 1)) (v t) := by
    intro t
    ext y
    constructor
    · rintro ⟨hy, hy1⟩
      obtain ⟨t', s, r, hs, hr, h⟩ := sector hn y
      have h1 : s + r ≤ 1 := by have := hy t'; rw [h, dl, sp, sp'] at this; linarith
      rw [h, dl] at hy1
      have p1 := (dot_le hn t (t' - 1)).1
      have p2 := (dot_le hn t t').1
      have q1 := mul_nonneg hs (sub_nonneg.2 p1)
      have q2 := mul_nonneg hr (sub_nonneg.2 p2)
      have hsr : s + r = 1 := by linarith
      have z1 : s * (1 - a t ⬝ᵥ v (t' - 1)) = 0 := by linarith
      have z2 : r * (1 - a t ⬝ᵥ v t') = 0 := by linarith
      have inS : ∀ i, a t ⬝ᵥ v i = 1 → v i ∈ segment ℝ (v (t - 1)) (v t) := fun i hi => by
        rcases (dot_le hn t i).2.1 hi with rfl | rfl
        exacts [right_mem_segment ℝ _ _, left_mem_segment ℝ _ _]
      rw [h]
      rcases mul_eq_zero.1 z1 with e1 | e1
      · have e2 : r = 1 := by linarith
        rw [e1, e2, zero_smul, one_smul, zero_add]
        rw [e2, one_mul] at z2
        exact inS _ (by linarith)
      · rcases mul_eq_zero.1 z2 with e2 | e2
        · have e3 : s = 1 := by linarith
          rw [e2, e3, zero_smul, one_smul, add_zero]
          exact inS _ (by linarith)
        · exact convex_segment (𝕜 := ℝ) _ _ (inS _ (by linarith)) (inS _ (by linarith)) hs hr hsr
    · rintro ⟨s, r, hs, hr, hsr, rfl⟩
      exact ⟨cvx (mem _) (mem _) hs hr hsr, by rw [dl, sp, sp']; linarith⟩
  have uniq : ∀ (i : ZMod n) (x : Fin 2 → ℝ), x ∈ polygon n → a i ⬝ᵥ x = 1 → a (i + 1) ⬝ᵥ x = 1 → x = v i := by
    intro i x hx h1 h2
    obtain ⟨s, r, hs, hr, hsr, rfl⟩ := (side i ▸ (⟨hx, h1⟩ : x ∈ {y ∈ polygon n | a i ⬝ᵥ y = 1}) : x ∈ segment ℝ (v (i - 1)) (v i))
    rw [dl, (dot_le hn (i + 1) i).2.2 (.inr (by ring))] at h2
    have h3 : a (i + 1) ⬝ᵥ v (i - 1) ≠ 1 := fun h => by
      have n1 : ((1 : ℕ) : ZMod n) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
      have n2 : ((2 : ℕ) : ZMod n) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
      rcases (dot_le hn (i + 1) (i - 1)).2.1 h with e | e
      · exact n2 (by push_cast; linear_combination -e)
      · exact n1 (by push_cast; linear_combination -e)
    have h4 : s = 0 := by
      have : s * (a (i + 1) ⬝ᵥ v (i - 1) - 1) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h3)
    rw [h4, show r = 1 by linarith, zero_smul, one_smul, zero_add]
  have next : ∀ i : ZMod n, a (i + 1) ⬝ᵥ v i = 1 := fun i => (dot_le hn (i + 1) i).2.2 (.inr (by ring))
  refine ⟨hull, ?_, side, ?_, fun t => ?_⟩
  · refine Set.Subset.antisymm (hull ▸ extremePoints_convexHull_subset) ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨mem i, fun x hx y hy hm => ?_⟩
    obtain ⟨s, r, hs, hr, hsr, h⟩ := hm
    have g : ∀ t : ZMod n, a t ⬝ᵥ v i = 1 → a t ⬝ᵥ x = 1 := fun t ht => by
      rw [← h, dl] at ht
      have h1 := mul_nonneg hr.le (sub_nonneg.2 (hy t))
      have h2 : s * (1 - a t ⬝ᵥ x) ≤ 0 := by linarith
      have h3 := hx t
      by_contra hc
      have := mul_pos hs (sub_pos.2 (lt_of_le_of_ne h3 hc))
      linarith
    exact uniq i x hx (g i (sp' i)) (g (i + 1) (next i))
  · intro i j hij
    rcases (dot_le hn i j).2.1 (hij ▸ sp' i) with h | h
    · exact h.symm
    · rcases (dot_le hn (i + 1) j).2.1 (hij ▸ next i) with h' | h'
      · exfalso
        have n2 : ((2 : ℕ) : ZMod n) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
        exact n2 (by push_cast; linear_combination h - h')
      · rw [h']; ring
  · have e1 : th n / 2 = Real.pi / n := by rw [th]; ring
    have e2 : ang t = 2 * Real.pi * t.val / n := by rw [ang, th]; ring
    funext l; fin_cases l <;> simp [v, e1, e2] <;> ring

/-- each vector of the plane is a combination of two consecutive `a_t` with factors that are not negative -/
theorem sector_a [NeZero n] (hn : 7 ≤ n) (y : Fin 2 → ℝ) : ∃ (t : ZMod n) (s r : ℝ), 0 ≤ s ∧ 0 ≤ r ∧ y = s • a t + r • a (t + 1) := by
  obtain ⟨t0, t1⟩ := PT4.Cap.Cnt.th_bd hn
  have hpi := Real.pi_gt_three
  have hS : 0 < Real.sin (th n) := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith)
  have ai : ∀ k : ℤ, a (k : ZMod n) = ![Real.cos (k * th n), Real.sin (k * th n)] := fun k => by
    obtain ⟨m, hm⟩ := PT4.Cap.Level.ang_int k (k : ZMod n) rfl
    rw [a, hm, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  obtain ⟨ρ, φ, hρ, e0, e1⟩ : ∃ ρ φ : ℝ, 0 ≤ ρ ∧ y 0 = ρ * Real.cos φ ∧ y 1 = ρ * Real.sin φ :=
    ⟨‖(⟨y 0, y 1⟩ : ℂ)‖, Complex.arg ⟨y 0, y 1⟩, norm_nonneg _, (Complex.norm_mul_cos_arg (⟨y 0, y 1⟩ : ℂ)).symm, (Complex.norm_mul_sin_arg (⟨y 0, y 1⟩ : ℂ)).symm⟩
  set u := φ / th n with hu
  set k := ⌊u⌋ with hk
  set f := u - k with hf
  have f0 : 0 ≤ f := by have := Int.floor_le u; linarith
  have f1 : f < 1 := by have := Int.lt_floor_add_one u; linarith
  have hφ : φ = k * th n + f * th n := by rw [hf, hu]; field_simp; ring
  refine ⟨(k : ZMod n), ρ / Real.sin (th n) * Real.sin ((1 - f) * th n), ρ / Real.sin (th n) * Real.sin (f * th n), ?_, ?_, ?_⟩
  · exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))
  · exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))
  · rw [show (k : ZMod n) + 1 = ((k + 1 : ℤ) : ZMod n) by push_cast; ring, ai, ai, show ((k + 1 : ℤ) : ℝ) * th n = k * th n + th n by push_cast; ring]
    generalize (k : ℝ) * th n = ψ at hφ ⊢
    funext l
    fin_cases l
    · show y 0 = _ * Real.cos ψ + _ * Real.cos (ψ + th n)
      rw [e0, hφ, show (1 - f) * th n = th n - f * th n by ring, Real.sin_sub, Real.cos_add ψ (f * th n), Real.cos_add ψ (th n)]
      field_simp; ring
    · show y 1 = _ * Real.sin ψ + _ * Real.sin (ψ + th n)
      rw [e1, hφ, show (1 - f) * th n = th n - f * th n by ring, Real.sin_sub, Real.sin_add ψ (f * th n), Real.sin_add ψ (th n)]
      field_simp; ring

/-- the vertices of the free sum of two regular `n`-gons in complementary planes of `ℝ⁴` -/
noncomputable def freeSum (n : ℕ) : ZMod n ⊕ ZMod n → Fin 4 → ℝ
  | .inl i => pr (v i) 0
  | .inr j => pr 0 (v j)

/-- the vertices of the tetrahedron `conv(e ∪ f)` for the side `e = [v_{t-1}, v_t]` and the side `f` with the number `r` -/
def tet (t r : ZMod n) : Set (ZMod n ⊕ ZMod n) := {.inl (t - 1), .inl t, .inr (r - 1), .inr r}

theorem form_side [NeZero n] (hn : 7 ≤ n) (b : ℝ) (p : Fin 2 → ℝ) (h : ∀ i : ZMod n, 0 ≤ b + p ⬝ᵥ v i) :
    0 ≤ b ∧ (b = 0 → ∀ i : ZMod n, p ⬝ᵥ v i = 0) ∧ (0 < b → ∃ t : ZMod n, ∀ i, b + p ⬝ᵥ v i = 0 → i = t - 1 ∨ i = t) := by
  obtain ⟨t, s, r, hs, hr, e⟩ := sector_a hn (-p)
  have pv : ∀ i : ZMod n, p ⬝ᵥ v i = -(s * (a t ⬝ᵥ v i) + r * (a (t + 1) ⬝ᵥ v i)) := fun i => by
    rw [← neg_neg p, e, neg_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct]; rfl
  have h1 : a t ⬝ᵥ v t = 1 := (dot_le hn t t).2.2 (.inl rfl)
  have h2 : a (t + 1) ⬝ᵥ v t = 1 := (dot_le hn (t + 1) t).2.2 (.inr (by ring))
  have h3 := h t
  rw [pv, h1, h2] at h3
  refine ⟨by linarith, fun hb i => ?_, fun hb => ?_⟩
  · rw [pv, show s = 0 by linarith, show r = 0 by linarith]; ring
  · have z : ∀ i, b + p ⬝ᵥ v i = 0 → s * (1 - a t ⬝ᵥ v i) = 0 ∧ r * (1 - a (t + 1) ⬝ᵥ v i) = 0 ∧ s + r = b := fun i hi => by
      rw [pv] at hi
      have q1 := mul_nonneg hs (sub_nonneg.2 (dot_le hn t i).1)
      have q2 := mul_nonneg hr (sub_nonneg.2 (dot_le hn (t + 1) i).1)
      refine ⟨by linarith, by linarith, by linarith⟩
    by_cases h0 : s = 0
    · refine ⟨t + 1, fun i hi => ?_⟩
      obtain ⟨-, z2, z3⟩ := z i hi
      have := (mul_eq_zero.1 z2).resolve_left (by intro h; linarith)
      exact ((dot_le hn (t + 1) i).2.1 (by linarith)).symm
    · refine ⟨t, fun i hi => ?_⟩
      have := (mul_eq_zero.1 (z i hi).1).resolve_left h0
      exact ((dot_le hn t i).2.1 (by linarith)).symm

/-- The facets of the free sum of two regular `n`-gons are the `n²` tetrahedra `conv(e ∪ f)`; the facets of two adjacent cells have a triangle in common. -/
theorem free_sum_facets [NeZero n] (hn : 7 ≤ n) :
    (∀ Z : Set (ZMod n ⊕ ZMod n), PT4Fin.IsFacet (freeSum n) Z ↔ ∃ t r, Z = tet t r) ∧
    Function.Injective (fun c : ZMod n × ZMod n => tet c.1 c.2) ∧
    (∀ t r : ZMod n, AffineIndependent ℝ ![freeSum n (.inl (t - 1)), freeSum n (.inl t), freeSum n (.inr (r - 1)), freeSum n (.inr r)]) ∧
    ∀ t r : ZMod n, tet t r ∩ tet (t + 1) r = {.inl t, .inr (r - 1), .inr r} ∧ tet t r ∩ tet t (r + 1) = {.inl (t - 1), .inl t, .inr r} := by
  have n1 : (1 : ZMod n) ≠ 0 := by
    have : ((1 : ℕ) : ZMod n) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
    simpa using this
  have n2 : (2 : ZMod n) ≠ 0 := by
    have : ((2 : ℕ) : ZMod n) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
    simpa using this
  have ml : ∀ t r i, (.inl i : ZMod n ⊕ ZMod n) ∈ tet t r ↔ i = t - 1 ∨ i = t := fun t r i => by simp [tet]
  have mr : ∀ t r j, (.inr j : ZMod n ⊕ ZMod n) ∈ tet t r ↔ j = r - 1 ∨ j = r := fun t r j => by simp [tet]
  have two : ∀ t t' : ZMod n, (t - 1 = t' - 1 ∨ t - 1 = t') → (t = t' - 1 ∨ t = t') → t = t' := fun t t' h h' => by
    rcases h' with h' | h'
    · rcases h with h | h
      · linear_combination h
      · exact absurd (by linear_combination h' - h : (2 : ZMod n) = 0) n2
    · exact h'
  have sub : ∀ t r t' r' : ZMod n, tet t r ⊆ tet t' r' → t = t' ∧ r = r' := fun t r t' r' h =>
    ⟨two _ _ ((ml _ r' _).1 (h ((ml t r _).2 (.inl rfl)))) ((ml _ r' _).1 (h ((ml t r _).2 (.inr rfl)))),
      two _ _ ((mr t' _ _).1 (h ((mr t r _).2 (.inl rfl)))) ((mr t' _ _).1 (h ((mr t r _).2 (.inr rfl))))⟩
  have vl : ∀ (b : ℝ) (c : Fin 4 → ℝ) (i : ZMod n), b + ∑ k, c k * freeSum n (.inl i) k = b + ![c 0, c 1] ⬝ᵥ v i := fun b c i => by
    simp [freeSum, pr, Fin.sum_univ_four, dotProduct, Fin.sum_univ_two]
  have vr : ∀ (b : ℝ) (c : Fin 4 → ℝ) (j : ZMod n), b + ∑ k, c k * freeSum n (.inr j) k = b + ![c 2, c 3] ⬝ᵥ v j := fun b c i => by
    simp [freeSum, pr, Fin.sum_univ_four, dotProduct, Fin.sum_univ_two]
  have face : ∀ t r : ZMod n, PU6.IsFace (freeSum n) (tet t r) := fun t r => by
    have el : ∀ i, (1 : ℝ) + ∑ k, ![-a t 0, -a t 1, -a r 0, -a r 1] k * freeSum n (.inl i) k = 1 - a t ⬝ᵥ v i := fun i => by
      rw [vl]; simp [dotProduct, Fin.sum_univ_two]; ring
    have er : ∀ j, (1 : ℝ) + ∑ k, ![-a t 0, -a t 1, -a r 0, -a r 1] k * freeSum n (.inr j) k = 1 - a r ⬝ᵥ v j := fun i => by
      rw [vr]; simp [dotProduct, Fin.sum_univ_two]; ring
    refine ⟨1, ![-a t 0, -a t 1, -a r 0, -a r 1], ?_, ?_⟩
    · rintro (i | j)
      · rw [el]; exact sub_nonneg.2 (dot_le hn t i).1
      · rw [er]; exact sub_nonneg.2 (dot_le hn r j).1
    · ext (i | j)
      · rw [ml, Set.mem_ofPred_eq, el, sub_eq_zero, eq_comm (a := (1 : ℝ)), (dot_le hn t i).2, or_comm]
      · rw [mr, Set.mem_ofPred_eq, er, sub_eq_zero, eq_comm (a := (1 : ℝ)), (dot_le hn r j).2, or_comm]
  have cover : ∀ Z, PU6.IsFace (freeSum n) Z → Z ≠ Set.univ → ∃ t r, Z ⊆ tet t r := by
    rintro Z ⟨b, c, hc, rfl⟩ hne
    obtain ⟨b0, l0, l1⟩ := form_side hn b ![c 0, c 1] fun i => by rw [← vl]; exact hc _
    obtain ⟨-, r0, r1⟩ := form_side hn b ![c 2, c 3] fun i => by rw [← vr]; exact hc _
    rcases b0.eq_or_lt with hb | hb
    · refine absurd (Set.eq_univ_of_forall ?_) hne
      rintro (i | j)
      · show b + _ = 0; rw [vl, l0 hb.symm, ← hb, add_zero]
      · show b + _ = 0; rw [vr, r0 hb.symm, ← hb, add_zero]
    · obtain ⟨t, ht⟩ := l1 hb
      obtain ⟨r, hr⟩ := r1 hb
      refine ⟨t, r, ?_⟩
      rintro (i | j) h
      · exact (ml _ _ _).2 (ht i (by rw [← vl]; exact h))
      · exact (mr _ _ _).2 (hr j (by rw [← vr]; exact h))
  have nu : ∀ t r : ZMod n, tet t r ≠ Set.univ := fun t r h => by
    rcases (ml t r (t + 1)).1 (h ▸ Set.mem_univ _) with e | e
    · exact n2 (by linear_combination e)
    · exact n1 (by linear_combination e)
  refine ⟨fun Z => ⟨fun h => ?_, ?_⟩, fun c c' h => ?_, fun t r => ?_, fun t r => ⟨?_, ?_⟩⟩
  · obtain ⟨t, r, hs⟩ := cover Z h.1 h.2.1
    exact ⟨t, r, ((h.2.2 _ (face t r) hs).resolve_right (nu t r)).symm⟩
  · rintro ⟨t, r, rfl⟩
    refine ⟨face t r, nu t r, fun Z' hZ' hs => ?_⟩
    by_cases hu : Z' = Set.univ
    · exact .inr hu
    · obtain ⟨t', r', h'⟩ := cover Z' hZ' hu
      obtain ⟨rfl, rfl⟩ := sub _ _ _ _ (hs.trans h')
      exact .inl (Set.Subset.antisymm h' hs)
  · obtain ⟨h1, h2⟩ := sub _ _ _ _ (le_of_eq h)
    exact Prod.ext h1 h2
  · rw [affineIndependent_iff]
    intro s w h0 h1
    have ext0 : ∀ f : Fin 4 → ℝ, ∑ e ∈ s, w e * f e = ∑ e, (if e ∈ s then w e else 0) * f e := fun f => by
      simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    set c : Fin 4 → ℝ := fun e => if e ∈ s then w e else 0
    have coord : ∀ k : Fin 4, ∑ e, c e * (![freeSum n (.inl (t - 1)), freeSum n (.inl t), freeSum n (.inr (r - 1)), freeSum n (.inr r)] e k) = 0 := fun k => by
      rw [← ext0]; have := congrFun h1 k; simpa [Finset.sum_apply] using this
    have sum0 : c 0 + c 1 + c 2 + c 3 = 0 := by
      have := ext0 fun _ => 1
      simp only [mul_one, h0, Fin.sum_univ_four] at this
      exact this.symm
    have pair : ∀ (t : ZMod n) (x y : ℝ), x * v (t - 1) 0 + y * v t 0 = 0 → x * v (t - 1) 1 + y * v t 1 = 0 → x = 0 ∧ y = 0 := by
      intro t x y h1 h2
      have d : ∀ s : ZMod n, x * (a s ⬝ᵥ v (t - 1)) + y * (a s ⬝ᵥ v t) = 0 := fun s => by
        simp only [dotProduct, Fin.sum_univ_two]; linear_combination a s 0 * h1 + a s 1 * h2
      have d1 := d t
      have d2 := d (t + 1)
      rw [(dot_le hn t (t - 1)).2.2 (.inr rfl), (dot_le hn t t).2.2 (.inl rfl)] at d1
      rw [(dot_le hn (t + 1) t).2.2 (.inr (by ring))] at d2
      have h3 : a (t + 1) ⬝ᵥ v (t - 1) ≠ 1 := fun h => by
        rcases (dot_le hn (t + 1) (t - 1)).2.1 h with e | e
        · exact n2 (by linear_combination -e)
        · exact n1 (by linear_combination -e)
      have h4 : x = 0 := by
        have : x * (a (t + 1) ⬝ᵥ v (t - 1) - 1) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h3)
      exact ⟨h4, by linarith⟩
    have k0 := coord 0
    have k1 := coord 1
    have k2 := coord 2
    have k3 := coord 3
    simp [Fin.sum_univ_four, freeSum, pr] at k0 k1 k2 k3
    obtain ⟨c0, c1⟩ := pair t _ _ k0 k1
    obtain ⟨c2, c3⟩ := pair r _ _ k2 k3
    intro e he
    have : c e = w e := ite_eq_left he
    rw [← this]
    fin_cases e
    exacts [c0, c1, c2, c3]
  · ext (i | j)
    · simp only [Set.mem_inter_iff, ml, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, or_false]
      constructor
      · rintro ⟨h | h, h' | h'⟩
        · rw [h']; ring
        · exact absurd (by linear_combination h - h' : (2 : ZMod n) = 0) n2
        · exact h
        · exact h
      · rintro rfl; exact ⟨.inr rfl, .inl (by ring)⟩
    · simp only [Set.mem_inter_iff, mr, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq, false_or, and_self]
  · ext (i | j)
    · simp only [Set.mem_inter_iff, ml, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, or_false, and_self]
    · simp only [Set.mem_inter_iff, mr, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq, false_or]
      constructor
      · rintro ⟨h | h, h' | h'⟩
        · rw [h']; ring
        · exact absurd (by linear_combination h - h' : (2 : ZMod n) = 0) n2
        · exact h
        · exact h
      · rintro rfl; exact ⟨.inr rfl, .inl (by ring)⟩

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.regular_polygon
#print axioms UniquePolytopes.Text.free_sum_facets
