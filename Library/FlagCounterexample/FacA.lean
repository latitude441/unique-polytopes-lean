/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagCounterexample.End

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. pt(t) = (t, t^2). For n >= 3, PP n is the convex polygon in R^2 with the vertices pt(0), ..., pt(n-1), given by its n sides: the function sv(n, t, p) of the side t is p2 - (2t+1) p1 + t(t+1) for t + 1 < n and (n-1) p1 - p2 for the last side, and PP n p says that sv(n, t, p) >= 0 for all t < n. mx(theta, p, p') = (1 - theta) p + theta p'. Adj n a b says that a and b are the ends of a side with the smaller number first: b = a + 1 < n, or a = 0 and b = n - 1. For points p, q in R^2 and e in R^5, T(p, q)(e) = e0 + p1 e1 + p2 e2 + q1 e3 + q2 e4. So T(pt a, pt r)(e) is the value at (a, r) of the function e0 + e1 x + e2 x^2 + e3 z + e4 z^2, and T is affine in p and in q.

The polygon. sv is an affine function, so sv_mx holds, and sv(p + s d) = sv(p) + s svl(d) with its linear part svl (sv_dir).
sv_pt: for s + 1 < n the value of the side s at pt(t) is (t - s)(t - s - 1), which is >= 0 for integers and 0 exactly for t = s and t = s + 1. For s = n - 1 the value is t (n - 1 - t), which is >= 0 for 0 <= t <= n - 1 and 0 exactly for t = 0 and t = n - 1. So all pt(t) are in the polygon, and the polygon is convex (PP_pt, PP_mx).
adj_lt: read off from the definition with n >= 3.
PP_box: let p be in the polygon. The side 0 gives p2 >= p1 and the last side gives p2 <= (n-1) p1. So (n-2) p1 >= 0 and p1 >= 0. The side n - 2 gives p2 >= (2n-3) p1 - (n-2)(n-1); with p2 <= (n-1) p1 this gives (n-2)(p1 - (n-1)) <= 0, so p1 <= n - 1. Then p2 >= p1 >= 0 and p2 <= (n-1) p1 <= (n-1)^2.
PP_cases: suppose that some side function t is 0 at p. If t + 1 < n, then p is on the line through pt(t) and pt(t+1). The neighbouring side functions, or the bounds of p1 at the ends, give t <= p1 <= t + 1. If p1 is t or t + 1, then p is a vertex; if not, p = mx(p1 - t, pt t, pt(t+1)). If t = n - 1, then p2 = (n-1) p1 with 0 <= p1 <= n - 1, and p is pt(0), pt(n-1) or mx(p1/(n-1), pt 0, pt(n-1)). If no side function is 0 at p, then all are positive.
PP_par: let k be an integer with 0 <= k <= n - 2 and k <= p1 <= k + 1. The side k gives p2 >= (2k+1) p1 - k(k+1) = p1^2 - (p1 - k)(p1 - k - 1) >= p1^2. Such a k exists by PP_box.

Directions. Dir n p d says that p + s d is in the polygon for all small |s|. This holds for every d if all side functions are positive at p (dir_int), for d = pt(b) - pt(a) if p is inside the segment from pt(a) to pt(b) (dir_edge), for d = 0 if p is in the polygon (dir_zero), and with d also for its multiples (dir_smul).

T_mx1, T_mx2: T is affine in the first and in the second point.
mean_zero: let 0 < theta < 1 and (1 - theta) A + theta B = 0. If A = 0, then B = 0. If not, theta A B = -(1 - theta) A^2 < 0.

rimmin. Let e, f be in R^5. Suppose that the function of e has no change of sign along the sides of the two polygons: for each side {a, b} of the first polygon and each vertex r of the second, the values at (pt a, pt r) and (pt b, pt r) do not have a negative product (N1), and the same with the factors exchanged (N2). Let (p, q) be a point of the product of the two polygons with T(p, q)(e) = 0. Let S be the set of the points of the product with T(e) = 0. It is closed and bounded (PP_box), so it is compact, and it is not empty. Let S' be the set of the points of S at which T(f) has its minimum over S. S' is compact and not empty, so it has an extreme point (z1, z2).
There are no directions at this point (key): let d, d' be directions of the two polygons at z1, z2 with d1 e1 + d2 e2 + d'1 e3 + d'2 e4 = 0. Then the points (z1 + s d, z2 + s d') are in S for small |s|. T(f) is affine in s and has its minimum at s = 0, so it is constant in s, and these points are in S'. As (z1, z2) is extreme, d = 0 and d' = 0.
By PP_cases each of z1, z2 is a vertex, inside a side, or inside the polygon.
If one of them is inside its polygon, all directions are possible there, and in R^2 there is a d that is not 0 with the one linear equation; this contradicts the statement before.
If z1 is inside a side {a, b} and z2 inside a side {a', b'}, then the directions pt(b) - pt(a) and pt(b') - pt(a') and all their multiples are possible, and some combination that is not 0 satisfies the one linear equation. This is a contradiction.
If z1 = pt(t) is a vertex and z2 is inside a side {a', b'}, then 0 = (1 - theta) A + theta B with A, B the values at (pt t, pt a'), (pt t, pt b'). By mean_zero either A B < 0, against N2, or A = B = 0, and then the direction (0, pt(b') - pt(a')) satisfies the equation, a contradiction. The case with z2 a vertex and z1 inside a side is the same with N1.
So both are vertices, z1 = pt(t) and z2 = pt(r). Then T(pt t, pt r)(e) = 0, and T(pt t, pt r)(f) is the minimum of T(f) on S, so it is at most T(p, q)(f).

The other results of the file.
Geometry of the dual polytope of the host: the polygon on the points (t, t^2); the point (p, q) of a face; and the lemma of the extreme points: on a hyperplane section of a product of two polygons whose hyperplane has no strict sign change on a grid edge, each linear form is smallest at a cell of the hyperplane.
PP n: the polygon with the vertices (t, t^2), t = 0..n-1, given by its n sides. (1) A point of PP n is a vertex, or a mean of the two ends of one side, or all sides are positive there. (2) Let S = {(p,q) in PP n x PP m : e = 0} for a form e with no strict sign change on a grid edge, f a second form, and z an extreme point of the set where f is smallest on S. If p is inside PP n, some direction d has e(d) = 0 and z +- s d is in S: no extreme point; the same for q. If p is inside a side and q is a vertex, then e is 0 at both ends (no sign change), so e is constant on the side: again a direction. If both are inside sides, a combination of the two directions keeps e = 0. So z is a cell. (3) A valid inequality of `pol` is a form y on R^5 that is >= 0 on all vectors `vec`; the sides 0, n-2, n-1 give y_0 >= 0 and y_0 = 0 only for y = 0; so y / y_0 = (1, p, q) with p in PP n, q in PP m.

=== STATEMENTS
* sv_mx : For natural numbers n, t, a real theta and points p, p' of R^2, sv(n, t, (1 - theta) p + theta p') = (1 - theta) sv(n, t, p) + theta sv(n, t, p'). Here sv(n, t, p) = p2 - (2t+1) p1 + t(t+1) if t + 1 < n, and (n-1) p1 - p2 if not.
  Reader verdict: FAITHFUL
* sv_pt : For natural numbers t < n and s < n, with pt(t) = (t, t^2): sv(n, s, pt(t)) >= 0, and sv(n, s, pt(t)) = 0 if and only if t = s or t = s', where s' = s + 1 if s + 1 < n and s' = 0 if not.
  Reader verdict: FAITHFUL
* adj_lt : Let n >= 3 and let (a, b) satisfy: b = a + 1 and b < n, or a = 0 and b + 1 = n. Then a < n, b < n and a is not b.
  Reader verdict: FAITHFUL
* PP_box : Let n >= 3 and let p in R^2 satisfy sv(n, t, p) >= 0 for all t < n. Then 0 <= p1 <= n - 1 and 0 <= p2 <= (n-1)^2.
  Reader verdict: FAITHFUL
* PP_cases : Let n >= 3 and let p in R^2 satisfy sv(n, t, p) >= 0 for all t < n. Then p = pt(t) for some t < n; or p = (1 - theta) pt(a) + theta pt(b) for some 0 < theta < 1 and a, b with b = a + 1 < n or (a, b) = (0, n-1); or sv(n, t, p) > 0 for all t < n.
  Reader verdict: FAITHFUL
* PP_par : Let n >= 3 and let p in R^2 satisfy sv(n, t, p) >= 0 for all t < n. Then p1^2 <= p2.
  Reader verdict: FAITHFUL
* T_mx1 : For a real theta, points p, p', q of R^2 and e in R^5, T((1 - theta) p + theta p', q)(e) = (1 - theta) T(p, q)(e) + theta T(p', q)(e), where T(p, q)(e) = e0 + p1 e1 + p2 e2 + q1 e3 + q2 e4.
  Reader verdict: FAITHFUL
* T_mx2 : For a real theta, points p, q, q' of R^2 and e in R^5, T(p, (1 - theta) q + theta q')(e) = (1 - theta) T(p, q)(e) + theta T(p, q')(e).
  Reader verdict: FAITHFUL
* mean_zero : Let A, B, theta be real numbers with 0 < theta < 1 and (1 - theta) A + theta B = 0. Then A = 0 and B = 0, or A B < 0.
  Reader verdict: FAITHFUL
* rimmin : Let n >= 3, m >= 3 and e, f in R^5. Call (a, b) a side pair for n if b = a + 1 < n or (a = 0 and b + 1 = n). Suppose that for each side pair (a, b) for n and each r < m it is not true that T(pt a, pt r)(e) T(pt b, pt r)(e) < 0, and that for each side pair (a, b) for m and each t < n it is not true that T(pt t, pt a)(e) T(pt t, pt b)(e) < 0. Let p, q in R^2 satisfy sv(n, t, p) >= 0 for all t < n, sv(m, t, q) >= 0 for all t < m, and T(p, q)(e) = 0. Then there are natural numbers t < n and r < m with T(pt t, pt r)(e) = 0 and T(pt t, pt r)(f) <= T(p, q)(f).
  Reader verdict: FAITHFUL
* PP : Let PP n be the polygon with the vertices (t,t^2), t = 0,..,n-1. A point of it is a vertex, or inside a side, or strictly inside (PP_cases). Let e, f be two forms on the product of PP n and PP m, and let e have no strict sign change between neighbouring cells. If e is 0 at a point (p,q) of the product, then e is 0 at some cell (t,r), and f at (t,r) is at most f at (p,q) (rimmin).
-/

/-! # Flag counterexample: fac a

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith Topology

namespace PT4.Acn

/-! ## 1. The polygon on the points (t, t^2), t = 0, .., n-1 -/

/-- the value of side number t at p -/
def sv (n t : ℕ) (p : ℝ × ℝ) : ℝ := if t + 1 < n then p.2 - (2 * t + 1) * p.1 + t * (t + 1) else (n - 1) * p.1 - p.2
/-- its linear part -/
def svl (n t : ℕ) (d : ℝ × ℝ) : ℝ := if t + 1 < n then d.2 - (2 * t + 1) * d.1 else (n - 1) * d.1 - d.2
/-- the polygon -/
def PP (n : ℕ) (p : ℝ × ℝ) : Prop := ∀ t < n, 0 ≤ sv n t p
/-- mean of two points -/
def mx (θ : ℝ) (p p' : ℝ × ℝ) : ℝ × ℝ := ((1 - θ) * p.1 + θ * p'.1, (1 - θ) * p.2 + θ * p'.2)
/-- a and b are the ends of a side -/
def Adj (n a b : ℕ) : Prop := (b = a + 1 ∧ b < n) ∨ (a = 0 ∧ b + 1 = n)

theorem sv_mx (n t : ℕ) (θ : ℝ) (p p' : ℝ × ℝ) : sv n t (mx θ p p') = (1 - θ) * sv n t p + θ * sv n t p' := by
  unfold sv mx; split_ifs <;> ring

theorem sv_dir (n t : ℕ) (p d : ℝ × ℝ) (s : ℝ) : sv n t (p.1 + s * d.1, p.2 + s * d.2) = sv n t p + s * svl n t d := by
  unfold sv svl; split_ifs <;> ring

theorem sv_pt {n t s : ℕ} (ht : t < n) (hs : s < n) : 0 ≤ sv n s (pt t) ∧ (sv n s (pt t) = 0 ↔ t = s ∨ t = if s + 1 < n then s + 1 else 0) := by
  unfold sv pt
  by_cases h : s + 1 < n
  · simp only [h, if_true]
    have e : (t : ℝ) ^ 2 - (2 * s + 1) * t + s * (s + 1) = ((t : ℝ) - s) * (t - s - 1) := by ring
    rw [e]
    rcases Nat.lt_or_ge s t with q | q
    · have q' : (s : ℝ) + 1 ≤ t := by exact_mod_cast q
      refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
      rw [mul_eq_zero]
      constructor
      · rintro (k | k)
        · exfalso; linarith
        · right; have : (t : ℝ) = s + 1 := by linarith
          exact_mod_cast this
      · rintro (k | k)
        · omega
        · right; rw [k]; push_cast; ring
    · have q' : (t : ℝ) ≤ s := by exact_mod_cast q
      refine ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith), ?_⟩
      rw [mul_eq_zero]
      constructor
      · rintro (k | k)
        · left; have : (t : ℝ) = s := by linarith
          exact_mod_cast this
        · exfalso; linarith
      · rintro (k | k)
        · left; rw [k]; ring
        · omega
  · simp only [h, if_false]
    have hn : (n : ℝ) = s + 1 := by exact_mod_cast (by omega : n = s + 1)
    have q' : (t : ℝ) ≤ s := by exact_mod_cast (by omega : t ≤ s)
    have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have e : ((n : ℝ) - 1) * t - (t : ℝ) ^ 2 = (t : ℝ) * (s - t) := by rw [hn]; ring
    rw [e]
    refine ⟨mul_nonneg t0 (by linarith), ?_⟩
    rw [mul_eq_zero]
    constructor
    · rintro (k | k)
      · right; exact_mod_cast k
      · left; have : (t : ℝ) = s := by linarith
        exact_mod_cast this
    · rintro (k | k)
      · right; rw [k]; ring
      · left; rw [k]; simp

theorem PP_pt {n t : ℕ} (ht : t < n) : PP n (pt t) := fun _ hs => (sv_pt ht hs).1

theorem PP_mx {n : ℕ} {p p' : ℝ × ℝ} (h : PP n p) (h' : PP n p') {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : PP n (mx θ p p') := by
  intro t ht
  rw [sv_mx]
  exact add_nonneg (mul_nonneg (by linarith) (h t ht)) (mul_nonneg h0 (h' t ht))

theorem adj_lt {n a b : ℕ} (hn : 3 ≤ n) (h : Adj n a b) : a < n ∧ b < n ∧ a ≠ b := by unfold Adj at h; omega

/-- a box -/
theorem PP_box {n : ℕ} (hn : 3 ≤ n) {p : ℝ × ℝ} (h : PP n p) : 0 ≤ p.1 ∧ p.1 ≤ n - 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (n - 1) * (n - 1) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have a0 := h 0 (by omega)
  have a1 := h (n - 1) (by omega)
  have a2 := h (n - 2) (by omega)
  simp only [sv, show 0 + 1 < n by omega, if_true] at a0
  simp only [sv, show ¬ (n - 1 + 1 < n) by omega, if_false] at a1
  simp only [sv, show n - 2 + 1 < n by omega, if_true] at a2
  rw [Nat.cast_sub (by omega : 2 ≤ n)] at a2
  push_cast at a0 a2
  have b0 : 0 ≤ p.1 := by
    by_contra q
    have : ((n : ℝ) - 2) * p.1 < 0 := mul_neg_of_pos_of_neg (by linarith) (not_le.1 q)
    linarith
  have b1 : p.1 ≤ n - 1 := by
    by_contra q
    have : 0 < ((n : ℝ) - 2) * (p.1 - (n - 1)) := mul_pos (by linarith) (by linarith [not_le.1 q])
    linarith
  refine ⟨b0, b1, by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_left b1 (by linarith : (0 : ℝ) ≤ n - 1)
  linarith

/-- a point of the polygon is a vertex, or inside a side, or inside the polygon -/
theorem PP_cases {n : ℕ} (hn : 3 ≤ n) {p : ℝ × ℝ} (h : PP n p) :
    (∃ t, t < n ∧ p = pt t) ∨ (∃ (a b : ℕ) (θ : ℝ), Adj n a b ∧ 0 < θ ∧ θ < 1 ∧ p = mx θ (pt a) (pt b)) ∨ ∀ t < n, 0 < sv n t p := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨B0, B1, -, -⟩ := PP_box hn h
  by_cases hz : ∃ t < n, sv n t p = 0
  swap
  · right; right
    intro t ht
    exact lt_of_le_of_ne (h t ht) fun e => hz ⟨t, ht, e.symm⟩
  obtain ⟨t, ht, e⟩ := hz
  by_cases h1 : t + 1 < n
  · simp only [sv, h1, if_true] at e
    have lo : (t : ℝ) ≤ p.1 := by
      rcases Nat.eq_zero_or_pos t with k | k
      · rw [k]; simpa using B0
      · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        have := h u (by omega)
        simp only [sv, show u + 1 < n by omega, if_true] at this
        push_cast at e ⊢
        linarith
    have hi : p.1 ≤ t + 1 := by
      by_cases k : t + 2 < n
      · have := h (t + 1) (by omega)
        simp only [sv, show t + 1 + 1 < n by omega, if_true] at this
        push_cast at this
        linarith
      · have : (n : ℝ) = t + 2 := by exact_mod_cast (by omega : n = t + 2)
        rw [this] at B1; linarith
    rcases lo.eq_or_lt with k | k
    · left; refine ⟨t, ht, Prod.ext k.symm ?_⟩
      show p.2 = (t : ℝ) ^ 2
      rw [← k] at e; linarith
    rcases hi.eq_or_lt with k' | k'
    · left; refine ⟨t + 1, h1, Prod.ext (by show p.1 = ((t + 1 : ℕ) : ℝ); push_cast; exact k') ?_⟩
      show p.2 = ((t + 1 : ℕ) : ℝ) ^ 2
      rw [k'] at e; push_cast; linarith
    right; left
    refine ⟨t, t + 1, p.1 - t, Or.inl ⟨rfl, h1⟩, by linarith, by linarith, Prod.ext ?_ ?_⟩
    · show p.1 = (1 - (p.1 - t)) * (t : ℝ) + (p.1 - t) * ((t + 1 : ℕ) : ℝ)
      push_cast; ring
    · show p.2 = (1 - (p.1 - t)) * (t : ℝ) ^ 2 + (p.1 - t) * ((t + 1 : ℕ) : ℝ) ^ 2
      push_cast; linarith
  · simp only [sv, h1, if_false] at e
    have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have pos : (0 : ℝ) < n - 1 := by linarith
    rcases B0.eq_or_lt with k | k
    · left; refine ⟨0, by omega, Prod.ext (by simpa [pt] using k.symm) ?_⟩
      rw [← k] at e; simp [pt]; linarith
    rcases B1.eq_or_lt with k' | k'
    · left; refine ⟨n - 1, by omega, Prod.ext (by show p.1 = ((n - 1 : ℕ) : ℝ); rw [hn1]; exact k') ?_⟩
      show p.2 = ((n - 1 : ℕ) : ℝ) ^ 2
      rw [hn1]; rw [k'] at e; linarith
    right; left
    refine ⟨0, n - 1, p.1 / (n - 1), Or.inr ⟨rfl, by omega⟩, div_pos k pos, (div_lt_one pos).2 k', Prod.ext ?_ ?_⟩
    · show p.1 = (1 - p.1 / (n - 1)) * ((0 : ℕ) : ℝ) + p.1 / (n - 1) * ((n - 1 : ℕ) : ℝ)
      rw [hn1]; field_simp; simp
    · show p.2 = (1 - p.1 / (n - 1)) * ((0 : ℕ) : ℝ) ^ 2 + p.1 / (n - 1) * ((n - 1 : ℕ) : ℝ) ^ 2
      have e' : p.2 = (n - 1) * p.1 := by linarith
      have e2 : p.1 / ((n : ℝ) - 1) * ((n : ℝ) - 1) ^ 2 = p.1 * (n - 1) := by field_simp
      rw [hn1, e2, e']; push_cast; ring

/-- the polygon is above the parabola -/
theorem PP_par {n : ℕ} (hn : 3 ≤ n) {p : ℝ × ℝ} (h : PP n p) : p.1 ^ 2 ≤ p.2 := by
  obtain ⟨B0, B1, -, -⟩ := PP_box hn h
  have key : ∀ k : ℕ, k + 1 < n → (k : ℝ) ≤ p.1 → p.1 ≤ k + 1 → p.1 ^ 2 ≤ p.2 := by
    intro k hk h1 h2
    have := h k (by omega)
    simp only [sv, hk, if_true] at this
    have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
    linarith
  rcases B1.eq_or_lt with k | k
  · refine key (n - 2) (by omega) ?_ ?_ <;> rw [Nat.cast_sub (by omega : 2 ≤ n)] <;> push_cast <;> linarith
  · have f0 := Nat.floor_le B0
    have f1 := Nat.lt_floor_add_one p.1
    refine key ⌊p.1⌋₊ ?_ f0 f1.le
    have : ((⌊p.1⌋₊ : ℕ) : ℝ) + 1 < n := by linarith
    exact_mod_cast this

/-! ## 2. Directions -/

/-- small moves in the directions d and -d stay in the polygon -/
def Dir (n : ℕ) (p d : ℝ × ℝ) : Prop := ∃ ε > 0, ∀ s : ℝ, |s| ≤ ε → PP n (p.1 + s * d.1, p.2 + s * d.2)

theorem dir_int {n : ℕ} {p : ℝ × ℝ} (h : ∀ t < n, 0 < sv n t p) (d : ℝ × ℝ) : Dir n p d := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Finset.range n, 0 < sv n t p + s * svl n t d := by
    rw [Filter.eventually_all_finset]
    intro t ht
    have c : Continuous fun s : ℝ => sv n t p + s * svl n t d := by fun_prop
    exact (isOpen_lt continuous_const c).mem_nhds (by simpa using h t (Finset.mem_range.1 ht))
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε / 2, by linarith, fun s hs t ht => ?_⟩
  rw [sv_dir]
  exact (he (by rw [Real.dist_eq, sub_zero]; linarith) t (Finset.mem_range.2 ht)).le

theorem dir_edge {n a b : ℕ} (ha : a < n) (hb : b < n) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : Dir n (mx θ (pt a) (pt b)) ((b : ℝ) - a, (b : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
  refine ⟨min θ (1 - θ), lt_min h0 (by linarith), fun s hs => ?_⟩
  have hs' := abs_le.1 hs
  have m1 := min_le_left θ (1 - θ)
  have m2 := min_le_right θ (1 - θ)
  have e : ((mx θ (pt a) (pt b)).1 + s * ((b : ℝ) - a), (mx θ (pt a) (pt b)).2 + s * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2)) = mx (θ + s) (pt a) (pt b) := by
    refine Prod.ext ?_ ?_ <;> simp only [mx, pt] <;> ring
  show PP n ((mx θ (pt a) (pt b)).1 + s * ((b : ℝ) - a), (mx θ (pt a) (pt b)).2 + s * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2))
  rw [e]
  exact PP_mx (PP_pt ha) (PP_pt hb) (by linarith) (by linarith)

theorem dir_smul {n : ℕ} {p d : ℝ × ℝ} (h : Dir n p d) (k : ℝ) : Dir n p (k * d.1, k * d.2) := by
  obtain ⟨ε, e0, he⟩ := h
  have k0 : 0 < |k| + 1 := by positivity
  refine ⟨ε / (|k| + 1), div_pos e0 k0, fun s hs => ?_⟩
  have := he (s * k) (by
    rw [abs_mul]
    calc |s| * |k| ≤ ε / (|k| + 1) * (|k| + 1) := mul_le_mul hs (by linarith) (abs_nonneg k) (by positivity)
      _ = ε := by field_simp)
  simpa [mul_assoc] using this

theorem dir_zero {n : ℕ} {p : ℝ × ℝ} (h : PP n p) : Dir n p (0, 0) := ⟨1, one_pos, fun s _ => by simpa using h⟩

/-! ## 3. The lemma of the extreme points -/

theorem T_mx1 (θ : ℝ) (p p' q : ℝ × ℝ) (e : Fin 5 → ℝ) : T (mx θ p p') q e = (1 - θ) * T p q e + θ * T p' q e := by simp only [T, mx]; ring

theorem T_mx2 (θ : ℝ) (p q q' : ℝ × ℝ) (e : Fin 5 → ℝ) : T p (mx θ q q') e = (1 - θ) * T p q e + θ * T p q' e := by simp only [T, mx]; ring

abbrev E4 := (ℝ × ℝ) × (ℝ × ℝ)

theorem mean_zero {A B θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (h : (1 - θ) * A + θ * B = 0) : (A = 0 ∧ B = 0) ∨ A * B < 0 := by
  by_cases hA : A = 0
  · left; refine ⟨hA, ?_⟩
    rw [hA, mul_zero, zero_add] at h
    exact (mul_eq_zero.1 h).resolve_left h0.ne'
  · right
    have e : θ * (A * B) = -((1 - θ) * (A * A)) := by linear_combination A * h
    have p : 0 < (1 - θ) * (A * A) := mul_pos (by linarith) (mul_self_pos.2 hA)
    have : θ * (A * B) < 0 := by rw [e]; linarith
    by_contra hh
    have := mul_nonneg h0.le (not_lt.1 hh)
    linarith

theorem rimmin {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (e f : Fin 5 → ℝ)
    (N1 : ∀ a b r : ℕ, Adj n a b → r < m → ¬ T (pt a) (pt r) e * T (pt b) (pt r) e < 0)
    (N2 : ∀ a b t : ℕ, Adj m a b → t < n → ¬ T (pt t) (pt a) e * T (pt t) (pt b) e < 0)
    {p q : ℝ × ℝ} (hp : PP n p) (hq : PP m q) (h0 : T p q e = 0) :
    ∃ t r : ℕ, t < n ∧ r < m ∧ T (pt t) (pt r) e = 0 ∧ T (pt t) (pt r) f ≤ T p q f := by
  have cT : ∀ g : Fin 5 → ℝ, Continuous fun x : E4 => T x.1 x.2 g := fun g => by unfold T; fun_prop
  have cP : ∀ k : ℕ, IsClosed {x : ℝ × ℝ | PP k x} := by
    intro k
    have : {x : ℝ × ℝ | PP k x} = ⋂ t, ⋂ (_ : t < k), {x | 0 ≤ sv k t x} := by ext x; simp [PP]
    rw [this]
    refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le continuous_const ?_
    unfold sv; split_ifs <;> fun_prop
  let S : Set E4 := {x | PP n x.1 ∧ PP m x.2 ∧ T x.1 x.2 e = 0}
  have clS : IsClosed S := ((cP n).preimage continuous_fst).inter (((cP m).preimage continuous_snd).inter (isClosed_eq (cT e) continuous_const))
  have hS : IsCompact S := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc ((0, 0) : ℝ × ℝ) ((n : ℝ) - 1, ((n : ℝ) - 1) * (n - 1)) ×ˢ Set.Icc ((0, 0) : ℝ × ℝ) ((m : ℝ) - 1, ((m : ℝ) - 1) * (m - 1)))) clS ?_
    rintro ⟨x, y⟩ ⟨hx, hy, -⟩
    obtain ⟨a1, a2, a3, a4⟩ := PP_box hn hx
    obtain ⟨b1, b2, b3, b4⟩ := PP_box hm hy
    exact ⟨⟨⟨a1, a3⟩, ⟨a2, a4⟩⟩, ⟨⟨b1, b3⟩, ⟨b2, b4⟩⟩⟩
  obtain ⟨z0, hz0, hmin⟩ := hS.exists_isMinOn ⟨(p, q), hp, hq, h0⟩ (cT f).continuousOn
  have hmin' : ∀ x ∈ S, T z0.1 z0.2 f ≤ T x.1 x.2 f := fun x hx => hmin hx
  have hS' : IsCompact (S ∩ {x | T x.1 x.2 f = T z0.1 z0.2 f}) := hS.inter_right (isClosed_eq (cT f) continuous_const)
  obtain ⟨z, hz⟩ := hS'.extremePoints_nonempty ⟨z0, hz0, rfl⟩
  obtain ⟨⟨hzS, hzf⟩, hext⟩ := hz
  obtain ⟨z1, z2⟩ := z
  obtain ⟨hz1, hz2, hz3⟩ := hzS
  simp only at hz1 hz2 hz3 hzf
  -- no direction
  have key : ∀ d d' : ℝ × ℝ, Dir n z1 d → Dir m z2 d' → d.1 * e 1 + d.2 * e 2 + d'.1 * e 3 + d'.2 * e 4 = 0 → d = (0, 0) ∧ d' = (0, 0) := by
    rintro d d' ⟨ε, e0, he⟩ ⟨ε', e0', he'⟩ hl
    have mp : 0 < min ε ε' := lt_min e0 e0'
    have inS : ∀ s : ℝ, |s| ≤ min ε ε' → (((z1.1 + s * d.1, z1.2 + s * d.2), (z2.1 + s * d'.1, z2.2 + s * d'.2)) : E4) ∈ S := by
      intro s hs
      refine ⟨he s (hs.trans (min_le_left _ _)), he' s (hs.trans (min_le_right _ _)), ?_⟩
      show T _ _ e = 0
      simp only [T] at hz3 ⊢
      linear_combination hz3 + s * hl
    have a1 := inS (min ε ε') (by rw [abs_of_pos mp])
    have a2 := inS (-(min ε ε')) (by rw [abs_neg, abs_of_pos mp])
    have b1 := hmin' _ a1
    have b2 := hmin' _ a2
    rw [← hzf] at b1 b2
    have c1 : T (z1.1 + min ε ε' * d.1, z1.2 + min ε ε' * d.2) (z2.1 + min ε ε' * d'.1, z2.2 + min ε ε' * d'.2) f = T z1 z2 f := by
      simp only [T] at b1 b2 ⊢; linarith
    have c2 : T (z1.1 + -(min ε ε') * d.1, z1.2 + -(min ε ε') * d.2) (z2.1 + -(min ε ε') * d'.1, z2.2 + -(min ε ε') * d'.2) f = T z1 z2 f := by
      simp only [T] at b1 b2 ⊢; linarith
    have seg : ((z1, z2) : E4) ∈ openSegment ℝ (((z1.1 + min ε ε' * d.1, z1.2 + min ε ε' * d.2), (z2.1 + min ε ε' * d'.1, z2.2 + min ε ε' * d'.2)) : E4)
        ((z1.1 + -(min ε ε') * d.1, z1.2 + -(min ε ε') * d.2), (z2.1 + -(min ε ε') * d'.1, z2.2 + -(min ε ε') * d'.2)) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp <;> ring
    have r := hext ⟨a1, c1.trans hzf⟩ ⟨a2, c2.trans hzf⟩ seg
    have r1 := congrArg (fun x : E4 => x.1.1) r
    have r2 := congrArg (fun x : E4 => x.1.2) r
    have r3 := congrArg (fun x : E4 => x.2.1) r
    have r4 := congrArg (fun x : E4 => x.2.2) r
    simp only [add_eq_left, mul_eq_zero, mp.ne', false_or] at r1 r2 r3 r4
    exact ⟨Prod.ext r1 r2, Prod.ext r3 r4⟩
  have ker : ∀ u v : ℝ, ∃ d : ℝ × ℝ, d ≠ (0, 0) ∧ d.1 * u + d.2 * v = 0 := by
    intro u v
    by_cases h : v = 0
    · exact ⟨(0, 1), by simp, by simp [h]⟩
    · exact ⟨(v, -u), by simp [h], by simp; ring⟩
  have pne : ∀ {a b : ℕ}, a ≠ b → ((b : ℝ) - a, (b : ℝ) ^ 2 - (a : ℝ) ^ 2) ≠ ((0, 0) : ℝ × ℝ) := by
    intro a b hab h
    have : (b : ℝ) - a = 0 := congrArg Prod.fst h
    exact hab (by exact_mod_cast (by linarith : (a : ℝ) = b))
  rcases PP_cases hn hz1 with ⟨t, ht, e1⟩ | ⟨a, b, θ, hab, t0, t1, e1⟩ | hi
  · rcases PP_cases hm hz2 with ⟨r, hr, e2⟩ | ⟨a', b', θ', hab', t0', t1', e2⟩ | hi
    · refine ⟨t, r, ht, hr, by rw [← e1, ← e2]; exact hz3, ?_⟩
      rw [← e1, ← e2, hzf]; exact hmin' (p, q) ⟨hp, hq, h0⟩
    · exfalso
      obtain ⟨l1, l2, l3⟩ := adj_lt hm hab'
      rw [e1, e2, T_mx2] at hz3
      rcases mean_zero t0' t1' hz3 with ⟨q1, q2⟩ | q
      · have := key (0, 0) ((b' : ℝ) - a', (b' : ℝ) ^ 2 - (a' : ℝ) ^ 2) (dir_zero hz1) (by rw [e2]; exact dir_edge l1 l2 t0' t1') (by simp only [T, pt] at q1 q2 ⊢; linear_combination q2 - q1)
        exact pne l3 this.2
      · exact N2 a' b' t hab' ht q
    · exfalso
      obtain ⟨d, d0, hd⟩ := ker (e 3) (e 4)
      exact d0 (key (0, 0) d (dir_zero hz1) (dir_int hi d) (by simp only; linear_combination hd)).2
  · obtain ⟨k1, k2, k3⟩ := adj_lt hn hab
    rcases PP_cases hm hz2 with ⟨r, hr, e2⟩ | ⟨a', b', θ', hab', t0', t1', e2⟩ | hi
    · exfalso
      rw [e1, e2, T_mx1] at hz3
      rcases mean_zero t0 t1 hz3 with ⟨q1, q2⟩ | q
      · have := key ((b : ℝ) - a, (b : ℝ) ^ 2 - (a : ℝ) ^ 2) (0, 0) (by rw [e1]; exact dir_edge k1 k2 t0 t1) (dir_zero hz2) (by simp only [T, pt] at q1 q2 ⊢; linear_combination q2 - q1)
        exact pne k3 this.1
      · exact N1 a b r hab hr q
    · exfalso
      obtain ⟨l1, l2, l3⟩ := adj_lt hm hab'
      have D1 : Dir n z1 ((b : ℝ) - a, (b : ℝ) ^ 2 - (a : ℝ) ^ 2) := by rw [e1]; exact dir_edge k1 k2 t0 t1
      have D2 : Dir m z2 ((b' : ℝ) - a', (b' : ℝ) ^ 2 - (a' : ℝ) ^ 2) := by rw [e2]; exact dir_edge l1 l2 t0' t1'
      obtain ⟨c, c0, hc⟩ := ker (((b : ℝ) - a) * e 1 + ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) * e 2) (((b' : ℝ) - a') * e 3 + ((b' : ℝ) ^ 2 - (a' : ℝ) ^ 2) * e 4)
      have := key _ _ (dir_smul D1 c.1) (dir_smul D2 c.2) (by simp only; linear_combination hc)
      apply c0
      refine Prod.ext ?_ ?_
      · by_contra h
        apply pne k3
        have u1 : c.1 * ((b : ℝ) - a) = 0 := congrArg Prod.fst this.1
        have u2 : c.1 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) = 0 := congrArg Prod.snd this.1
        exact Prod.ext ((mul_eq_zero.1 u1).resolve_left h) ((mul_eq_zero.1 u2).resolve_left h)
      · by_contra h
        apply pne l3
        have u1 : c.2 * ((b' : ℝ) - a') = 0 := congrArg Prod.fst this.2
        have u2 : c.2 * ((b' : ℝ) ^ 2 - (a' : ℝ) ^ 2) = 0 := congrArg Prod.snd this.2
        exact Prod.ext ((mul_eq_zero.1 u1).resolve_left h) ((mul_eq_zero.1 u2).resolve_left h)
    · exfalso
      obtain ⟨d, d0, hd⟩ := ker (e 3) (e 4)
      exact d0 (key (0, 0) d (dir_zero hz1) (dir_int hi d) (by simp only; linear_combination hd)).2
  · exfalso
    obtain ⟨d, d0, hd⟩ := ker (e 1) (e 2)
    exact d0 (key d (0, 0) (dir_int hi d) (dir_zero hz2) (by simp only; linear_combination hd)).1

end PT4.Acn
