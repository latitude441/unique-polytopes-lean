/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwentyOne.Param
public import Library.TwentyOne.RunR
public import Library.TwentyOne.RunA
public import Library.TwentyOne.RunB
public import Library.TwentyOne.RunC

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file brings each realization of the incidence table of a polytope with 21 vertices into a normal form with four parameters.

Objects. The table has 21 vertices with the numbers 0, ..., 20 and 25 facets with the numbers 0, ..., 24. A realization X gives a vector of R^5 to each vertex i and a linear form (as a vector of R^5, with the number 50 + j) to each facet j except the facet 21. Geo X means: the dot product of a vertex and a form is 0 if the vertex is on the facet, and is positive if it is not. The facet 21 is not used.
A run is a list of steps. In each step a new object is found: it is on four known objects (vertices on forms, or forms on vertices) that are linearly independent by a triangular pattern, so it is determined up to a factor, and its coordinates are polynomials in the parameters. Or a step finds a factor that is not 0, because it divides the dot product of a vertex and a form that is positive. Inv ... p n says that the first p objects of a list are known up to factors that are not 0, and that the first n factors of a list are not 0. A run that passes the exact check extends Inv (run_sound). If a vertex is on a form, then the dot product is 0, and the factor of it that is not in the list is 0 (zer_sound). A product of dot products with known signs gives the sign of one factor (sgn1).

Start. There is a linear change of coordinates that takes the vertices 1, 7, 14, 3, 0 to multiples of the five coordinate vectors and the vertex 15 to (1, 1, 1, 1, 1). In these coordinates some more forms and vertices are known with the parameters x, q, a, u, k, C (the structure Raw).

mid. Two runs find 18 objects and 11 factors, and sign arguments give 1 < x < u, 0 < a < 1 and q > 1 (rawSigns). Put P = x u (q - 1), y = (u - 1)/(1 - a), K = -y k. Then P > 0, and y > u - 1 because 0 < 1 - a < 1. The form of the facet 10 is a multiple of (0, 0, 0, -(xu + P), xu), and the vertex 16 is a multiple of (u-1-y, u-1-y, -y, K, u-1-y). These are the data of the structure Mid.

last. 1. One run gives C != 0 and one linear equation for K with the coefficient C (x u + P) (eqK). So K is eliminated.
2. The next run gives C = u (eqC).
3. With these values the last run starts. After 27 objects a sign argument gives x u + P < x + u, the last inequality of the cell. Then P < x, because u(x - 1) > 0. So the seven factors x - P, y, P - u, x - y - 1, x - P + u, x u - P, x P - u^2 are not 0. For the last one, x P < x^2 < u^2. The rest of the run uses these factors and finds all 44 objects and 22 factors.

normal. Combine the start, mid and last. Four incidences that were not used to find an object give the four equations Z_0 = Z_1 = Z_2 = Z_3 = 0 (zer_sound).

=== STATEMENTS
* mid : Let Y be a family of vectors of R^5 and x, q, a, u, k, C real numbers with the data Raw Y x q a u k C (Y has the zeros and signs of the table, and the listed vertices and forms have the listed coordinates up to factors that are not 0). Then there are real numbers P, y, K with the data Mid Y x P y u K C: Y has the zeros and signs of the table; the vertices 0, 1, 3, 7, 14 are nonzero multiples of the coordinate vectors e_5, e_1, e_4, e_2, e_3; the vertex 15 is a nonzero multiple of (1,1,1,1,1); the forms 7, 10, 5 are nonzero multiples of (1, -x, 0, 0, x-1), (0, 0, 0, -(xu+P), xu), (-x, x^2 - xu + x + C, x(u-x), 0, 0); the vertex 16 is a nonzero multiple of (u-1-y, u-1-y, -y, K, u-1-y); and 1 < x < u, 0 < P, u - 1 < y.
  Reader verdict: FAITHFUL
* last : Assume Mid Y x P y u K C. Then (x, P, y, u) is in the cell (1 < x, x < u, 0 < P, u - 1 < y, x u + P < x + u), and all 44 objects of the last list are known: each of these vertices and forms of Y is a nonzero multiple of the vector of the list, whose coordinates are polynomials in x, P, y, u; also the 22 factors of the last list are not 0 at (x, P, y, u).
  Reader verdict: FAITHFUL
* normal : Let X be a family of vectors of R^5 with the zeros and signs of the table (Geo X; the facet 21 is not used). Then there are a linear bijection g of R^5 and real numbers x, P, y, u such that (x, P, y, u) is in the cell, the four polynomials Z_0, Z_1, Z_2, Z_3 are 0 at (x, P, y, u), and for each i < 44 the object number i of the list, written in the frame g (the inverse of g applied to a vertex, the form pulled back by g for a facet), is a nonzero multiple of the listed vector, whose coordinates are polynomials in x, P, y, u. The factors can be negative here.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4
namespace T21
open H

/-- the open cell -/
structure Cell (x P Y u : ℝ) : Prop where
  x1 : 1 < x
  xu : x < u
  P0 : 0 < P
  Yu : u - 1 < Y
  s : x * u + P < x + u

set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

theorem initR {Y : ℕ → E5} {x q a u k C : ℝ} (R : Raw Y x q a u k C) : Inv Rw.KN Rw.NZ Y (rr x q a u k C) 13 0 := by
  refine ⟨fun i hi => ?_, fun i hi => absurd hi (by omega)⟩
  interval_cases i
  · obtain ⟨s, h, e⟩ := R.p0; exact ⟨s, h, e.trans (by congr 1; refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, vc, Rw.KN, ev, rr] <;> first | ring1 | (left; ring1))⟩
  · obtain ⟨s, h, e⟩ := R.p1; exact ⟨s, h, e.trans (by congr 1; refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, vc, Rw.KN, ev, rr] <;> first | ring1 | (left; ring1))⟩
  · obtain ⟨s, h, e⟩ := R.p3; exact ⟨s, h, e.trans (by congr 1; refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, vc, Rw.KN, ev, rr] <;> first | ring1 | (left; ring1))⟩
  · obtain ⟨s, h, e⟩ := R.p7; exact ⟨s, h, e.trans (by congr 1; refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, vc, Rw.KN, ev, rr] <;> first | ring1 | (left; ring1))⟩
  · obtain ⟨s, h, e⟩ := R.p14; exact ⟨s, h, e.trans (by congr 1; refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, vc, Rw.KN, ev, rr] <;> first | ring1 | (left; ring1))⟩
  · obtain ⟨s, h, e⟩ := R.p15; exact ⟨s, h, e.trans (by congr 1; refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, vc, Rw.KN, ev, rr] <;> first | ring1 | (left; ring1))⟩
  · obtain ⟨s, h, e⟩ := R.f7; exact ⟨s, h, e.trans (by congr 1; refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, vc, Rw.KN, ev, rr] <;> first | ring1 | (left; ring1))⟩
  · obtain ⟨s, h, e⟩ := R.f10; exact ⟨s, h, e.trans (by congr 1; refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, vc, Rw.KN, ev, rr] <;> first | ring1 | (left; ring1))⟩
  · obtain ⟨s, h, e⟩ := R.f5; exact ⟨s, h, e.trans (by congr 1; refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, vc, Rw.KN, ev, rr] <;> first | ring1 | (left; ring1))⟩
  · obtain ⟨s, h, e⟩ := R.f0; exact ⟨s, h, e.trans (by congr 1; refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, vc, Rw.KN, ev, rr] <;> first | ring1 | (left; ring1))⟩
  · obtain ⟨s, h, e⟩ := R.f3; exact ⟨s, h, e.trans (by congr 1; refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, vc, Rw.KN, ev, rr] <;> first | ring1 | (left; ring1))⟩
  · obtain ⟨s, h, e⟩ := R.f4; exact ⟨s, h, e.trans (by congr 1; refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, vc, Rw.KN, ev, rr] <;> first | ring1 | (left; ring1))⟩
  · obtain ⟨s, h, e⟩ := R.p16; exact ⟨s, h, e.trans (by congr 1; refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, vc, Rw.KN, ev, rr] <;> first | ring1 | (left; ring1))⟩

/-- the signs of the raw numbers -/
theorem rawSigns {Y : ℕ → E5} {x q a u k C : ℝ} (R : Raw Y x q a u k C) : 1 < x ∧ x < u ∧ a < 1 ∧ 0 < a ∧ 1 < q := by
  have I : Inv Rw.KN Rw.NZ Y (rr x q a u k C) 18 11 := run_sound R.G _ (run_sound R.G _ (initR R) Rw.r0) Rw.r1
  have h0 := sgn1 R.G I _ 5 _ (by norm_num) Rw.g0
  have h1 := sgn1 R.G I _ 4 _ (by norm_num) Rw.g1
  have h2 := sgn1 R.G I _ 9 _ (by norm_num) Rw.g2
  have h3 := sgn1 R.G I _ 10 _ (by norm_num) Rw.g3
  have h4 := sgn1 R.G I _ 8 _ (by norm_num) Rw.g4
  simp [Rw.NZ, ev, rr] at h0 h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- the data of the later runs -/
structure Mid (Y : ℕ → E5) (x P y u K C : ℝ) : Prop where
  G : Geo Y
  p0 : ∃ s : ℝ, s ≠ 0 ∧ Y 0 = s • ![0, 0, 0, 0, 1]
  p1 : ∃ s : ℝ, s ≠ 0 ∧ Y 1 = s • ![1, 0, 0, 0, 0]
  p3 : ∃ s : ℝ, s ≠ 0 ∧ Y 3 = s • ![0, 0, 0, 1, 0]
  p7 : ∃ s : ℝ, s ≠ 0 ∧ Y 7 = s • ![0, 1, 0, 0, 0]
  p14 : ∃ s : ℝ, s ≠ 0 ∧ Y 14 = s • ![0, 0, 1, 0, 0]
  p15 : ∃ s : ℝ, s ≠ 0 ∧ Y 15 = s • ![1, 1, 1, 1, 1]
  f7 : ∃ s : ℝ, s ≠ 0 ∧ Y 57 = s • ![1, -x, 0, 0, x - 1]
  f10 : ∃ s : ℝ, s ≠ 0 ∧ Y 60 = s • ![0, 0, 0, -(x * u + P), x * u]
  f5 : ∃ s : ℝ, s ≠ 0 ∧ Y 55 = s • ![-x, x ^ 2 - x * u + x + C, x * (u - x), 0, 0]
  p16 : ∃ s : ℝ, s ≠ 0 ∧ Y 16 = s • ![u - 1 - y, u - 1 - y, -y, K, u - 1 - y]
  x1 : 1 < x
  xu : x < u
  P0 : 0 < P
  Yu : u - 1 < y

theorem mid {Y : ℕ → E5} {x q a u k C : ℝ} (R : Raw Y x q a u k C) : ∃ P y K, Mid Y x P y u K C := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := rawSigns R
  have a1 : 0 < 1 - a := by linarith
  have u1 : 0 < u - 1 := by linarith
  have x0 : 0 < x := by linarith
  have u0 : 0 < u := by linarith
  have y0 : 0 < (u - 1) / (1 - a) := div_pos u1 a1
  refine ⟨x * u * (q - 1), (u - 1) / (1 - a), -((u - 1) / (1 - a)) * k, R.G, R.p0, R.p1, R.p3, R.p7, R.p14, R.p15, R.f7, ?_, R.f5, ?_, h1, h2, ?_, ?_⟩
  · obtain ⟨s, h, e⟩ := R.f10
    refine ⟨s / (x * u), div_ne_zero h (mul_pos x0 u0).ne', e.trans ?_⟩
    refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp <;> field_simp <;> try ring
  · obtain ⟨s, h, e⟩ := R.p16
    have w : u - 1 - (u - 1) / (1 - a) = -((u - 1) / (1 - a)) * a := by field_simp; ring
    refine ⟨s / (-((u - 1) / (1 - a))), div_ne_zero h (neg_ne_zero.mpr y0.ne'), e.trans ?_⟩
    rw [w]
    generalize (u - 1) / (1 - a) = y at y0
    refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp <;> field_simp <;> try ring
  · exact mul_pos (mul_pos x0 u0) (by linarith)
  · rw [lt_div_iff₀ a1]; nlinarith

macro "fill" h:term " with " K:ident : tactic => `(tactic| (obtain ⟨s, h, e⟩ := $h; exact ⟨s, h, e.trans (by congr 1; refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, vc, $K:ident, ev, rr] <;> first | ring1 | (left; ring1))⟩))

section
variable {Y : ℕ → E5} {x P y u K C : ℝ}

theorem nz7 (M : Mid Y x P y u K C) : x ≠ 0 ∧ u ≠ 0 ∧ P ≠ 0 ∧ y - u + 1 ≠ 0 ∧ u - 1 ≠ 0 ∧ x - 1 ≠ 0 ∧ x - u ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := (⟨M.x1, M.xu, M.P0, M.Yu⟩ : 1 < x ∧ x < u ∧ 0 < P ∧ u - 1 < y)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

theorem initA (M : Mid Y x P y u K C) : Inv Aa.KN Aa.NZ Y (rr x P y u K C) 10 7 := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · interval_cases i
    · fill M.p0 with Aa.KN
    · fill M.p1 with Aa.KN
    · fill M.p3 with Aa.KN
    · fill M.p7 with Aa.KN
    · fill M.p14 with Aa.KN
    · fill M.p15 with Aa.KN
    · fill M.f7 with Aa.KN
    · fill M.f10 with Aa.KN
    · fill M.f5 with Aa.KN
    · fill M.p16 with Aa.KN
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := nz7 M
    interval_cases i
    · convert h1 using 1; simp [Aa.NZ, ev, rr]
    · convert h2 using 1; simp [Aa.NZ, ev, rr]
    · convert h3 using 1; simp [Aa.NZ, ev, rr]
    · convert h4 using 1; simp [Aa.NZ, ev, rr]; ring
    · convert h5 using 1; simp [Aa.NZ, ev, rr]; ring
    · convert h6 using 1; simp [Aa.NZ, ev, rr]; ring
    · convert h7 using 1; simp [Aa.NZ, ev, rr]; ring

/-- the equation for K, and C is not 0 -/
theorem eqK (M : Mid Y x P y u K C) : C ≠ 0 ∧ C * (x * u + P) * K = x ^ 2 * u ^ 2 - x * u ^ 3 - x * y * u * C + x * u ^ 2 * C - x ^ 2 * u + x * u ^ 2 + x * P * C
    - P * y * C - 2 * x * u * C + u ^ 2 * C - P * C := by
  have I : Inv Aa.KN Aa.NZ Y (rr x P y u K C) 28 14 := run_sound M.G _ (run_sound M.G _ (run_sound M.G _ (initA M) Aa.r0) Aa.r1) Aa.r2
  have h := zer_sound M.G I Aa.z0
  have h7 := I.2 7 (by norm_num)
  simp [Aa.NZ, ev, rr] at h7
  simp [Aa.Z0, ev, rr] at h
  exact ⟨h7, by linear_combination -h⟩

theorem initB (M : Mid Y x P y u K C) : Inv Bb.KN Bb.NZ Y (rr x P y u 0 C) 10 7 := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · interval_cases i
    · fill M.p0 with Bb.KN
    · fill M.p1 with Bb.KN
    · fill M.p3 with Bb.KN
    · fill M.p7 with Bb.KN
    · fill M.p14 with Bb.KN
    · fill M.p15 with Bb.KN
    · fill M.f7 with Bb.KN
    · fill M.f10 with Bb.KN
    · fill M.f5 with Bb.KN
    · obtain ⟨hC, hK⟩ := eqK M
      obtain ⟨s, h, e⟩ := M.p16
      have p1 : 0 < x * u + P := by
        have := mul_pos (by linarith [M.x1] : 0 < x) (by linarith [M.x1, M.xu] : 0 < u)
        linarith [M.P0]
      have hd : -(C * (x * u + P)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hC p1.ne')
      refine ⟨s / (-(C * (x * u + P))), div_ne_zero h hd, e.trans ?_⟩
      have e2 : (![u - 1 - y, u - 1 - y, -y, K, u - 1 - y] : E5) = (-(C * (x * u + P)))⁻¹ • evV (rr x P y u 0 C) (vc Bb.KN 9) := by
        rw [eq_comm, inv_smul_eq_iff₀ hd]
        refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, vc, Bb.KN, ev, rr]
        · ring
        · ring
        · ring
        · linear_combination hK
        · ring
      rw [e2, smul_smul, div_eq_mul_inv]
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := nz7 M
    interval_cases i
    · convert h1 using 1; simp [Bb.NZ, ev, rr]
    · convert h2 using 1; simp [Bb.NZ, ev, rr]
    · convert h3 using 1; simp [Bb.NZ, ev, rr]
    · convert h4 using 1; simp [Bb.NZ, ev, rr]; ring
    · convert h5 using 1; simp [Bb.NZ, ev, rr]; ring
    · convert h6 using 1; simp [Bb.NZ, ev, rr]; ring
    · convert h7 using 1; simp [Bb.NZ, ev, rr]; ring

theorem eqC (M : Mid Y x P y u K C) : C = u := by
  have I : Inv Bb.KN Bb.NZ Y (rr x P y u 0 C) 31 16 :=
    run_sound M.G _ (run_sound M.G _ (run_sound M.G _ (run_sound M.G _ (initB M) Bb.r0) Bb.r1) Bb.r2) Bb.r3
  have h := zer_sound M.G I Bb.z0
  simp [Bb.Z0, ev, rr] at h
  linarith

theorem initC (M : Mid Y x P y u K C) : Inv Cc.KN Cc.NZ Y (rr x P y u 0 0) 10 7 := by
  have hCu := eqC M
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · interval_cases i
    · fill M.p0 with Cc.KN
    · fill M.p1 with Cc.KN
    · fill M.p3 with Cc.KN
    · fill M.p7 with Cc.KN
    · fill M.p14 with Cc.KN
    · fill M.p15 with Cc.KN
    · fill M.f7 with Cc.KN
    · fill M.f10 with Cc.KN
    · have := M.f5
      rw [hCu] at this
      fill this with Cc.KN
    · obtain ⟨hC, hK⟩ := eqK M
      rw [hCu] at hK
      obtain ⟨s, h, e⟩ := M.p16
      have u0 : u ≠ 0 := by have := M.x1; have := M.xu; intro h; linarith
      have p1 : 0 < x * u + P := by
        have := mul_pos (by linarith [M.x1] : 0 < x) (by linarith [M.x1, M.xu] : 0 < u)
        linarith [M.P0]
      have hd := p1.ne'
      have hK' : (x * u + P) * K = x ^ 2 * u - x * y * u - x ^ 2 + x * P - P * y - x * u + u ^ 2 - P := mul_left_cancel₀ u0 (by linear_combination hK)
      refine ⟨s / (x * u + P), div_ne_zero h hd, e.trans ?_⟩
      have e2 : (![u - 1 - y, u - 1 - y, -y, K, u - 1 - y] : E5) = (x * u + P)⁻¹ • evV (rr x P y u 0 0) (vc Cc.KN 9) := by
        rw [eq_comm, inv_smul_eq_iff₀ hd]
        refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, vc, Cc.KN, ev, rr]
        · ring
        · ring
        · ring
        · linear_combination -hK'
        · ring
      rw [e2, smul_smul, div_eq_mul_inv]
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := nz7 M
    interval_cases i
    · convert h1 using 1; simp [Cc.NZ, ev, rr]
    · convert h2 using 1; simp [Cc.NZ, ev, rr]
    · convert h3 using 1; simp [Cc.NZ, ev, rr]
    · convert h4 using 1; simp [Cc.NZ, ev, rr]; ring
    · convert h5 using 1; simp [Cc.NZ, ev, rr]; ring
    · convert h6 using 1; simp [Cc.NZ, ev, rr]; ring
    · convert h7 using 1; simp [Cc.NZ, ev, rr]; ring

/-- the last run -/
theorem last (M : Mid Y x P y u K C) : Cell x P y u ∧ Inv Cc.KN Cc.NZ Y (rr x P y u 0 0) 44 22 := by
  have I : Inv Cc.KN Cc.NZ Y (rr x P y u 0 0) 27 14 := run_sound M.G _ (run_sound M.G _ (run_sound M.G _ (initC M) Cc.r0) Cc.r1) Cc.r2
  have h := sgn1 M.G I _ 11 _ (by norm_num) Cc.g0
  simp [Cc.NZ, ev, rr] at h
  have h1 := M.x1; have h2 := M.xu; have h3 := M.P0; have h4 := M.Yu
  have hs : x * u + P < x + u := by linarith
  have h5 : 0 < u * (x - 1) := mul_pos (by linarith) (by linarith)
  have h6 : P < x := by linarith
  refine ⟨⟨h1, h2, h3, h4, hs⟩, ?_⟩
  have I2 : Inv Cc.KN Cc.NZ Y (rr x P y u 0 0) 27 21 := by
    refine ⟨I.1, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i 14 with h7 | h7
    · exact I.2 i h7
    · have a1 : x - P ≠ 0 := by intro h; linarith
      have a2 : y ≠ 0 := by intro h; linarith
      have a3 : P - u ≠ 0 := by intro h; linarith
      have a4 : x - y - 1 ≠ 0 := by intro h; linarith
      have a5 : x - P + u ≠ 0 := by intro h; linarith
      have a6 : x * u - P ≠ 0 := by intro h; nlinarith
      have a7 : x * P - u ^ 2 ≠ 0 := by intro h; nlinarith
      interval_cases i
      · convert a1 using 1; simp [Cc.NZ, ev, rr]; try ring
      · convert a2 using 1; simp [Cc.NZ, ev, rr]; try ring
      · convert a3 using 1; simp [Cc.NZ, ev, rr]; try ring
      · convert a4 using 1; simp [Cc.NZ, ev, rr]; try ring
      · convert a5 using 1; simp [Cc.NZ, ev, rr]; try ring
      · convert a6 using 1; simp [Cc.NZ, ev, rr]; try ring
      · convert a7 using 1; simp [Cc.NZ, ev, rr]; try ring
  exact run_sound M.G _ (run_sound M.G _ I2 Cc.r3) Cc.r4
end

/-- NORMAL FORM of every realization -/
theorem normal {X : ℕ → E5} (G : Geo X) : ∃ (g : E5 ≃ₗ[ℝ] E5) (x P y u : ℝ), Cell x P y u ∧ ev (rr x P y u 0 0) Cc.Z0 = 0 ∧ ev (rr x P y u 0 0) Cc.Z1 = 0 ∧
    ev (rr x P y u 0 0) Cc.Z2 = 0 ∧ ev (rr x P y u 0 0) Cc.Z3 = 0 ∧
    ∀ i < 44, ∃ s : ℝ, s ≠ 0 ∧ pl g X (ob Cc.KN i) = s • evV (rr x P y u 0 0) (vc Cc.KN i) := by
  obtain ⟨g, x, q, a, u, k, C, R⟩ := raw G
  obtain ⟨P, y, K, M⟩ := mid R
  obtain ⟨c, I⟩ := last M
  exact ⟨g, x, P, y, u, c, zer_sound M.G I Cc.z0, zer_sound M.G I Cc.z1, zer_sound M.G I Cc.z2, zer_sound M.G I Cc.z3, I.1⟩

end T21
end PT4
#print axioms PT4.T21.normal
