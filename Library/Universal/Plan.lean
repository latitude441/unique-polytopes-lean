/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Universal.Caps
public import Library.Classes.Planar
public import Library.Classes.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE CAP CONDITIONS IN CODES. For a pattern `Dat` and one list of column numbers, each planar solution a (polygon, integer columns at (m, m^2), cap conditions) is given by points A(y), y a code, that satisfy `PC`: the cross rule of each chord cap, the square rule of each square cap, and the order of the polygon at each place.
Each code of a column is the code of exactly one t (code_surj, code_lt); A(y) = a(t). Rim cells are valid cells, so the two forms f, g of a cap have the sum 0 there; each row has a valid cell outside of two given columns, so the sum is not 0 on the whole row of the outer rim. Square cap, s = x - e, z = row - T: f(s) + g(z) is 0 at (0,+-5), (q,5), (P,7), (M,1), with q = 14 + w, P = 2 + u, M = -2 + m. So g is even, f(s) - f(0) = f2 s (s - q), and f2 (P^2 + M^2 - q (P + M)) = 0. If f2 = 0 then f and g are constant and the sum is 0 on the row 7, a contradiction. Order: the columns 2p, 2p+1, 2p+2 are neighbours, so there are two forms (sides of the polygon). If A(2p+1) = (x, x^2) then p < x < p+1 (`PC.rng`).

Notes on the statements. `planar` has the hypotheses of PT4.Eng.Input.rigid. The last clause turns numbers at the places into the column list.

=== STATEMENTS
* PC, rng : Words. The capped free sum of two polygons: the columns are the sides of a convex polygon whose vertices are the points (x, x^2) for the numbers x of a finite list; the rows are the sides of a second polygon, over integers; a cap is one more point, given by an elliptic function F(x,z) = la x^2 + mu z^2 + (linear terms); a cell (x, z) is a hole of the cap if F(x,z) < 0 and a rim cell if F(x,z) = 0; a valid cell is no hole of any cap. A weak system is such data with the conditions that make the sum a polytope; nothing is asked on rigidity.
-/

/-! # Universal: plan

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith PT4.Cls

namespace PT4.Gf

section

variable {Q R : Type} {D : Dat Q R} {fr : ℤ → ℝ}

/-- the points of the columns, by codes -/
structure PC (D : Dat Q R) (A : ℤ → ℝ × ℝ) : Prop where
  ev : ∀ m : ℕ, m ≤ D.N1 + 100 → A (2 * m) = pt m
  crs : ∀ q, ((A (D.o2 q)).1 - (A (D.o1 q)).1) * ((A (D.o4 q)).2 - (A (D.o3 q)).2) - ((A (D.o2 q)).2 - (A (D.o1 q)).2) * ((A (D.o4 q)).1 - (A (D.o3 q)).1) = 0
  sq : ∀ r, ∀ u m w : ℝ, A (2 * D.e r + 5) = pt (D.e r + (2 + u)) → A (2 * D.e r + -3) = pt (D.e r + (-2 + m)) → A (2 * D.e r + 29) = pt (D.e r + (14 + w)) → 14 + w ≠ 0 →
    (2 + u) ^ 2 + (-2 + m) ^ 2 = (14 + w) * (u + m)
  ord : ∀ p ∈ D.S, 1 ≤ p → (∃ u v w : ℝ, u + v * (A (2 * (p : ℤ))).1 + w * (A (2 * (p : ℤ))).2 = 0 ∧ u + v * (A (2 * (p : ℤ) + 1)).1 + w * (A (2 * (p : ℤ) + 1)).2 = 0 ∧
    0 < u + v * (A (2 * (p : ℤ) - 2)).1 + w * (A (2 * (p : ℤ) - 2)).2 ∧ 0 < u + v * (A (2 * (p : ℤ) + 2)).1 + w * (A (2 * (p : ℤ) + 2)).2) ∧
    ∃ u v w : ℝ, u + v * (A (2 * (p : ℤ) + 1)).1 + w * (A (2 * (p : ℤ) + 1)).2 = 0 ∧ u + v * (A (2 * (p : ℤ) + 2)).1 + w * (A (2 * (p : ℤ) + 2)).2 = 0 ∧
    0 < u + v * (A (2 * (p : ℤ))).1 + w * (A (2 * (p : ℤ))).2 ∧ 0 < u + v * (A (2 * (p : ℤ) + 4)).1 + w * (A (2 * (p : ℤ) + 4)).2

theorem PC.evz {A : ℤ → ℝ × ℝ} (h : PC D A) (m : ℤ) (h1 : 0 ≤ m) (h2 : m ≤ D.N1 + 100) : A (2 * m) = pt m := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  rw [h.ev k (by omega)]; simp

/-- the order: -/
theorem PC.rng {A : ℤ → ℝ × ℝ} (h : PC D A) (O : D.Ok) {p : ℕ} (hp : p ∈ D.S) (h1 : 1 ≤ p) {x : ℝ} (hx : A (2 * (p : ℤ) + 1) = pt (p + x)) : 0 < x ∧ x < 1 := by
  have pl := O.slt p hp
  obtain ⟨⟨u, v, w, a1, a2, a3, a4⟩, u', v', w', b1, b2, b3, b4⟩ := h.ord p hp h1
  rw [show 2 * (p : ℤ) - 2 = 2 * ((p : ℤ) - 1) by ring, h.evz _ (by omega) (by omega)] at a3
  rw [show 2 * (p : ℤ) + 2 = 2 * ((p : ℤ) + 1) by ring, h.evz ((p : ℤ) + 1) (by omega) (by omega)] at a4 b2
  rw [show 2 * (p : ℤ) + 4 = 2 * ((p : ℤ) + 2) by ring, h.evz ((p : ℤ) + 2) (by omega) (by omega)] at b4
  rw [h.evz _ (by omega) (by omega)] at a1 b3
  rw [hx] at a2 b1
  simp only [pt] at a1 a2 a3 a4 b1 b2 b3 b4
  push_cast at a1 a2 a3 a4 b1 b2 b3 b4
  generalize (p : ℝ) = P at *
  have x0 : x ≠ 0 := by rintro rfl; apply b3.ne'; linear_combination b1
  have x1 : x - 1 ≠ 0 := by intro q; have q' : x = 1 := by linarith
                            subst q'; apply a4.ne'; linear_combination a2
  have e1 : v = -w * (2 * P + x) := by
    have : x * (v + w * (2 * P + x)) = 0 := by linear_combination a2 - a1
    linear_combination (mul_eq_zero.1 this).resolve_left x0
  have e2 : v' = -w' * (2 * P + 1 + x) := by
    have : (x - 1) * (v' + w' * (2 * P + 1 + x)) = 0 := by linear_combination b1 - b2
    linear_combination (mul_eq_zero.1 this).resolve_left x1
  have c3 : 0 < w * (1 + x) := by have : u + v * (P - 1) + w * (P - 1) ^ 2 = w * (1 + x) := by rw [e1] at a1 ⊢; linear_combination a1
                                  linarith
  have c4 : 0 < w * (1 - x) := by have : u + v * (P + 1) + w * (P + 1) ^ 2 = w * (1 - x) := by rw [e1] at a1 ⊢; linear_combination a1
                                  linarith
  have d3 : 0 < w' * x := by have : u' + v' * P + w' * P ^ 2 = w' * x := by rw [e2] at b2 ⊢; linear_combination b2
                             linarith
  have d4 : 0 < w' * (2 - x) := by have : u' + v' * (P + 2) + w' * (P + 2) ^ 2 = w' * (2 - x) := by rw [e2] at b2 ⊢; linear_combination b2
                                   linarith
  have w0 : 0 < w := by nlinarith
  have w0' : 0 < w' := by nlinarith
  exact ⟨(mul_pos_iff_of_pos_left w0').1 d3, by have := (mul_pos_iff_of_pos_left w0).1 c4; linarith⟩

/-- the square rule -/
theorem sq_alg {f g : Fin 3 → ℝ} {E T u m w : ℝ} {p0 : ℝ × ℝ} (hq : 14 + w ≠ 0)
    (r1 : PT4.Arith.aff f (pt E) + PT4.Arith.aff g (pt (T + 5)) = 0) (r2 : PT4.Arith.aff f (pt E) + PT4.Arith.aff g (pt (T - 5)) = 0)
    (r3 : PT4.Arith.aff f (pt (E + (14 + w))) + PT4.Arith.aff g (pt (T + 5)) = 0) (r4 : PT4.Arith.aff f (pt (E + (2 + u))) + PT4.Arith.aff g (pt (T + 7)) = 0)
    (r5 : PT4.Arith.aff f (pt (E + (-2 + m))) + PT4.Arith.aff g (pt (T + 1)) = 0) (h0 : PT4.Arith.aff f p0 + PT4.Arith.aff g (pt (T + 7)) ≠ 0) :
    (2 + u) ^ 2 + (-2 + m) ^ 2 = (14 + w) * (u + m) := by
  simp only [PT4.Arith.aff, pt] at *
  have g1 : g 1 = -(2 * T) * g 2 := by linear_combination (r1 - r2) / 10
  have f1 : f 1 = -(f 2) * (2 * E + (14 + w)) := by
    have : (14 + w) * (f 1 + f 2 * (2 * E + (14 + w))) = 0 := by linear_combination r3 - r1
    linear_combination (mul_eq_zero.1 this).resolve_left hq
  rw [g1] at r1 r4 r5 h0
  rw [f1] at r1 r4 r5 h0
  have key : f 2 * ((2 + u) ^ 2 + (-2 + m) ^ 2 - (14 + w) * (u + m)) = 0 := by linear_combination r4 + r5 - 2 * r1
  rcases mul_eq_zero.1 key with q | q
  · exfalso
    rw [q] at r1 r4 h0
    have g2 : g 2 = 0 := by linear_combination (r4 - r1) / 24
    rw [g2] at r1 h0
    exact h0 (by linear_combination r1)
  · linarith

end

end PT4.Gf
