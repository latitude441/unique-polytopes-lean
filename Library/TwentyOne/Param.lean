/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwentyOne.Closure

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

OBJECTS. A table of a polytope with the vertices 0, ..., 20 and 25 facets, numbered 50, ..., 74, lists the vertices of each facet. The facet 71 is left out of the conditions. Geo X means: X assigns a vector of R^5 to each number; if a is a vertex and b one of the other 24 facets (or the reverse), then X_a . X_b = 0 if a is on b, and X_a . X_b > 0 if it is not. For a linear automorphism g of R^5 the family pl g X has the vectors g^(-1) X_a for the numbers below 50 and the pulled forms v -> X_a . g(v) for the other numbers.

Geo.pull. The value of a pulled form at a pulled vertex is the original value, so all zeros and signs are the same.

frame. The values of the forms 50, 53, 60, 56, 51 at the vectors of the vertices 14, 0, 3, 7, 1 form a triangular pattern with non-zero diagonal, so these five vectors are a basis of R^5. Write X_15 = c_1 X_1 + c_7 X_7 + c_14 X_14 + c_3 X_3 + c_0 X_0. The form 50 contains the vertices 0, 1, 3, 7 and not 14, 15, so c_14 is not 0; the forms 53 and 60 give that c_0 and c_3 are not 0, and the forms 54 and 57 give the same for c_7 and c_1. Let g send the unit vectors e_0, ..., e_4 to c_1 X_1, c_7 X_7, c_14 X_14, c_3 X_3, c_0 X_0. Then the pulled vectors are the unit vectors times the inverse coefficients, and X_15 becomes (1,1,1,1,1).

raw. Work in the frame of the lemma frame. A form that contains one of the vertices 1, 7, 14, 3, 0 has a zero at the matching coordinate, and a form that contains the vertex 15 has the coordinate sum 0. This gives the forms 50, 53, 54 up to a factor, the form 60 with one parameter q, the form 57 with one parameter x (and x is not 0 and not 1, because two of its coordinates are not 0), and the form 55 with the parameters u and C. The vertex 16 is on the forms 54 and 57 and not on 50: the first gives that its coordinates 0 and 1 are equal, the second (with x not 1) that the coordinate 4 is equal to them, and the third that the coordinate 2 is not 0; divide by it to get the shape (a, a, 1, k, a). Each factor is not zero because the vector is not zero.

=== STATEMENTS
* Geo.pull : If X has the zeros and positive values of the table (vertices 0 to 20, facets 50 to 74 without 71), then for each linear automorphism g of R^5 the family with g^(-1) X_a for a < 50 and the forms v -> X_a . g(v) for a >= 50 has them too.
  Reader verdict: FAITHFUL
* frame : If X has the zeros and positive values of the table, there are a linear automorphism g of R^5 and non-zero real numbers s_1, s_7, s_14, s_3, s_0 such that in the frame g the vectors of the vertices 1, 7, 14, 3, 0 are s_1 e_0, s_7 e_1, s_14 e_2, s_3 e_3, s_0 e_4 and the vector of the vertex 15 is (1,1,1,1,1).
  Reader verdict: FAITHFUL
* raw : If X has the zeros and positive values of the table, there are a linear automorphism g and real numbers x, q, a, u, k, C such that in the frame g: the vectors of the vertices 1, 7, 14, 3, 0 are non-zero multiples of e_0, e_1, e_2, e_3, e_4 and that of the vertex 15 of (1,1,1,1,1); the vector of the vertex 16 is a non-zero multiple of (a, a, 1, k, a); the forms 50, 53, 54, 55, 57, 60 are non-zero multiples of e_2, (0,0,-1,0,1), (1,-1,0,0,0), (-x, x^2 - xu + x + C, x(u-x), 0, 0), (1,-x,0,0,x-1), (0,0,0,-q,1). The pulled family again has the zeros and positive values of the table. The factors may be negative; that x is not 0 and not 1 is used in the proof but is not a part of the statement.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4
namespace T21
open H

theorem on_cases {a b : Nat} (h : on a b = true) : (a < 21 ∧ 50 ≤ b) ∨ (b < 21 ∧ 50 ≤ a) := by
  simp only [on, okV, okF, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact Or.inl ⟨h.1.1, h.1.2.1.1⟩
  · exact Or.inr ⟨h.1.1, h.1.2.1.1⟩
theorem off_cases {a b : Nat} (h : off a b = true) : (a < 21 ∧ 50 ≤ b) ∨ (b < 21 ∧ 50 ≤ a) := by
  simp only [off, okV, okF, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact Or.inl ⟨h.1.1, h.1.2.1.1⟩
  · exact Or.inr ⟨h.1.1, h.1.2.1.1⟩

/-- the objects in the frame g -/
noncomputable def pl (g : E5 ≃ₗ[ℝ] E5) (X : ℕ → E5) (a : ℕ) : E5 := if a < 50 then g.symm (X a) else Z.pull g (X a)

theorem pl_dot (g : E5 ≃ₗ[ℝ] E5) (X : ℕ → E5) {a b : ℕ} (h : (a < 21 ∧ 50 ≤ b) ∨ (b < 21 ∧ 50 ≤ a)) : pl g X a ⬝ᵥ pl g X b = X a ⬝ᵥ X b := by
  have key : ∀ a b, a < 21 → 50 ≤ b → pl g X a ⬝ᵥ pl g X b = X a ⬝ᵥ X b := by
    intro a b ha hb
    have h1 : a < 50 := by omega
    have h2 : ¬ b < 50 := by omega
    simp only [pl, h1, h2, ite_true, ite_false]
    rw [dotProduct_comm, ← Z.pull_dot, LinearEquiv.apply_symm_apply, dotProduct_comm]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key a b h1 h2
  · rw [dotProduct_comm, key b a h1 h2, dotProduct_comm]

theorem Geo.pull {X : ℕ → E5} (G : Geo X) (g : E5 ≃ₗ[ℝ] E5) : Geo (pl g X) :=
  ⟨fun a b h => by rw [pl_dot g X (on_cases h)]; exact G.z a b h, fun a b h => by rw [pl_dot g X (off_cases h)]; exact G.p a b h⟩

/-- the frame -/
theorem frame {X : ℕ → E5} (G : Geo X) : ∃ g : E5 ≃ₗ[ℝ] E5, ∃ s1 s7 s14 s3 s0 : ℝ, s1 ≠ 0 ∧ s7 ≠ 0 ∧ s14 ≠ 0 ∧ s3 ≠ 0 ∧ s0 ≠ 0 ∧
    pl g X 1 = s1 • ![1, 0, 0, 0, 0] ∧ pl g X 7 = s7 • ![0, 1, 0, 0, 0] ∧ pl g X 14 = s14 • ![0, 0, 1, 0, 0] ∧ pl g X 3 = s3 • ![0, 0, 0, 1, 0] ∧
    pl g X 0 = s0 • ![0, 0, 0, 0, 1] ∧ pl g X 15 = ![1, 1, 1, 1, 1] := by
  have h5 : LinearIndependent ℝ ![X 14, X 0, X 3, X 7, X 1] := by
    refine Z.tri _ ![X 50, X 53, X 60, X 56, X 51] (fun i => ?_) (fun i j hij => ?_)
    · fin_cases i
      · exact (G.p 50 14 rfl).ne'
      · exact (G.p 53 0 rfl).ne'
      · exact (G.p 60 3 rfl).ne'
      · exact (G.p 56 7 rfl).ne'
      · exact (G.p 51 1 rfl).ne'
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | exact G.z 50 _ rfl
        | exact G.z 53 _ rfl
        | exact G.z 60 _ rfl
        | exact G.z 56 _ rfl
  have hb : LinearIndependent ℝ ![X 1, X 7, X 14, X 3, X 0] := by
    have := h5.comp ![4, 3, 0, 2, 1] (by decide)
    convert this using 1
    funext k; fin_cases k <;> rfl
  obtain ⟨c, hc⟩ := Z.coords hb (X 15)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have ex : ∀ f, X f ⬝ᵥ X 15 = c 0 * (X f ⬝ᵥ X 1) + c 1 * (X f ⬝ᵥ X 7) + c 2 * (X f ⬝ᵥ X 14) + c 3 * (X f ⬝ᵥ X 3) + c 4 * (X f ⬝ᵥ X 0) := by
    intro f
    rw [hc]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have e0 := ex 50
  rw [G.z 50 1 rfl, G.z 50 7 rfl, G.z 50 3 rfl, G.z 50 0 rfl] at e0
  have p0 := G.p 50 15 rfl
  have q0 := G.p 50 14 rfl
  have c2 : 0 < c 2 := by
    refine Z.pl (b := X 50 ⬝ᵥ X 14) ?_ q0
    linarith
  have e3 := ex 53
  rw [G.z 53 1 rfl, G.z 53 7 rfl, G.z 53 3 rfl, G.z 53 15 rfl] at e3
  have q3 := G.p 53 14 rfl
  have q3' := G.p 53 0 rfl
  have c4 : c 4 < 0 := by
    by_contra hn
    have := mul_pos c2 q3
    have := mul_nonneg (not_lt.mp hn) q3'.le
    linarith
  have e10 := ex 60
  rw [G.z 60 1 rfl, G.z 60 7 rfl, G.z 60 14 rfl] at e10
  have p10 := G.p 60 15 rfl
  have q10 := G.p 60 3 rfl
  have q10' := G.p 60 0 rfl
  have c3 : 0 < c 3 := by
    refine Z.pl (b := X 60 ⬝ᵥ X 3) ?_ q10
    have := mul_neg_of_neg_of_pos c4 q10'
    linarith
  have e4 := ex 54
  rw [G.z 54 14 rfl, G.z 54 3 rfl, G.z 54 0 rfl, G.z 54 15 rfl] at e4
  have q4 := G.p 54 1 rfl
  have q4' := G.p 54 7 rfl
  have e7 := ex 57
  rw [G.z 57 14 rfl, G.z 57 3 rfl, G.z 57 15 rfl] at e7
  have q7 := G.p 57 1 rfl
  have q7' := G.p 57 7 rfl
  have q7'' := mul_neg_of_neg_of_pos c4 (G.p 57 0 rfl)
  have c0 : c 0 ≠ 0 := by
    intro h
    rw [h] at e4 e7
    have h1 : c 1 = 0 := (mul_eq_zero.mp (by linarith : c 1 * (X 54 ⬝ᵥ X 7) = 0)).resolve_right q4'.ne'
    rw [h1] at e7; linarith
  have c1 : c 1 ≠ 0 := by
    intro h
    rw [h] at e4 e7
    have h1 : c 0 = 0 := (mul_eq_zero.mp (by linarith : c 0 * (X 54 ⬝ᵥ X 1) = 0)).resolve_right q4.ne'
    exact c0 h1
  have hcn : ∀ i : Fin 5, c i ≠ 0 := by
    intro i; fin_cases i
    exacts [c0, c1, c2.ne', c3.ne', c4.ne]
  have hb' : LinearIndependent ℝ (fun i : Fin 5 => c i • (![X 1, X 7, X 14, X 3, X 0] : Fin 5 → E5) i) := by
    have := hb.units_smul (fun i => Units.mk0 (c i) (hcn i))
    exact this
  obtain ⟨g, hg⟩ := Z.exists_frame hb'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have key : ∀ (a : ℕ) (i : Fin 5) (v : E5), a < 50 → g v = c i • X a → pl g X a = (c i)⁻¹ • v := by
    intro a i v ha h
    simp only [pl, ha, ite_true]
    rw [LinearEquiv.symm_apply_eq, map_smul, h, smul_smul, inv_mul_cancel₀ (hcn i), one_smul]
  refine ⟨g, _, _, _, _, _, inv_ne_zero (hcn 0), inv_ne_zero (hcn 1), inv_ne_zero (hcn 2), inv_ne_zero (hcn 3), inv_ne_zero (hcn 4),
    key 1 0 _ (by norm_num) ?_, key 7 1 _ (by norm_num) ?_, key 14 2 _ (by norm_num) ?_, key 3 3 _ (by norm_num) ?_, key 0 4 _ (by norm_num) ?_, ?_⟩
  · rw [hg]; simp
  · rw [hg]; simp
  · rw [hg]; simp
  · rw [hg]; simp
  · rw [hg]; simp
  · simp only [pl, show (15 : ℕ) < 50 by norm_num, ite_true]
    rw [LinearEquiv.symm_apply_eq, hg, hc]; simp

/-- six numbers as an assignment -/
noncomputable def rr (a b c d e f : ℝ) : ℕ → ℝ
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => 0

/-- the data that all runs share: frame, F7, and what is known about the others -/
structure Raw (Y : ℕ → E5) (x q a u k C : ℝ) : Prop where
  G : Geo Y
  p0 : ∃ s : ℝ, s ≠ 0 ∧ Y 0 = s • ![0, 0, 0, 0, 1]
  p1 : ∃ s : ℝ, s ≠ 0 ∧ Y 1 = s • ![1, 0, 0, 0, 0]
  p3 : ∃ s : ℝ, s ≠ 0 ∧ Y 3 = s • ![0, 0, 0, 1, 0]
  p7 : ∃ s : ℝ, s ≠ 0 ∧ Y 7 = s • ![0, 1, 0, 0, 0]
  p14 : ∃ s : ℝ, s ≠ 0 ∧ Y 14 = s • ![0, 0, 1, 0, 0]
  p15 : ∃ s : ℝ, s ≠ 0 ∧ Y 15 = s • ![1, 1, 1, 1, 1]
  f7 : ∃ s : ℝ, s ≠ 0 ∧ Y 57 = s • ![1, -x, 0, 0, x - 1]
  f10 : ∃ s : ℝ, s ≠ 0 ∧ Y 60 = s • ![0, 0, 0, -q, 1]
  f5 : ∃ s : ℝ, s ≠ 0 ∧ Y 55 = s • ![-x, x ^ 2 - x * u + x + C, x * (u - x), 0, 0]
  f0 : ∃ s : ℝ, s ≠ 0 ∧ Y 50 = s • ![0, 0, 1, 0, 0]
  f3 : ∃ s : ℝ, s ≠ 0 ∧ Y 53 = s • ![0, 0, -1, 0, 1]
  f4 : ∃ s : ℝ, s ≠ 0 ∧ Y 54 = s • ![1, -1, 0, 0, 0]
  p16 : ∃ s : ℝ, s ≠ 0 ∧ Y 16 = s • ![a, a, 1, k, a]

theorem raw {X : ℕ → E5} (G : Geo X) : ∃ (g : E5 ≃ₗ[ℝ] E5) (x q a u k C : ℝ), Raw (pl g X) x q a u k C := by
  obtain ⟨g, s1, s7, s14, s3, s0, n1, n7, n14, n3, n0, e1, e7, e14, e3, e0, e15⟩ := frame G
  have GY := G.pull g
  suffices H : ∀ Y : ℕ → E5, Y = pl g X → ∃ x q a u k C : ℝ, Raw Y x q a u k C from ⟨g, H _ rfl⟩
  intro Y hY
  rw [← hY] at e1 e7 e14 e3 e0 e15 GY
  clear hY
  -- coordinates of the forms
  have k1 : ∀ f, Y f ⬝ᵥ Y 1 = Y f 0 * s1 := fun f => by rw [e1, Z.dot5]; simp
  have k7 : ∀ f, Y f ⬝ᵥ Y 7 = Y f 1 * s7 := fun f => by rw [e7, Z.dot5]; simp
  have k14 : ∀ f, Y f ⬝ᵥ Y 14 = Y f 2 * s14 := fun f => by rw [e14, Z.dot5]; simp
  have k3 : ∀ f, Y f ⬝ᵥ Y 3 = Y f 3 * s3 := fun f => by rw [e3, Z.dot5]; simp
  have k0 : ∀ f, Y f ⬝ᵥ Y 0 = Y f 4 * s0 := fun f => by rw [e0, Z.dot5]; simp
  have k15 : ∀ f, Y f ⬝ᵥ Y 15 = Y f 0 + Y f 1 + Y f 2 + Y f 3 + Y f 4 := fun f => by rw [e15, Z.dot5]; simp
  have z1 : ∀ f, on f 1 = true → Y f 0 = 0 := fun f h => (mul_eq_zero.mp ((k1 f).symm.trans (GY.z f 1 h))).resolve_right n1
  have z7 : ∀ f, on f 7 = true → Y f 1 = 0 := fun f h => (mul_eq_zero.mp ((k7 f).symm.trans (GY.z f 7 h))).resolve_right n7
  have z14 : ∀ f, on f 14 = true → Y f 2 = 0 := fun f h => (mul_eq_zero.mp ((k14 f).symm.trans (GY.z f 14 h))).resolve_right n14
  have z3 : ∀ f, on f 3 = true → Y f 3 = 0 := fun f h => (mul_eq_zero.mp ((k3 f).symm.trans (GY.z f 3 h))).resolve_right n3
  have z0 : ∀ f, on f 0 = true → Y f 4 = 0 := fun f h => (mul_eq_zero.mp ((k0 f).symm.trans (GY.z f 0 h))).resolve_right n0
  have z15 : ∀ f, on f 15 = true → Y f 0 + Y f 1 + Y f 2 + Y f 3 + Y f 4 = 0 := fun f h => (k15 f).symm.trans (GY.z f 15 h)
  have o1 : ∀ f, off f 1 = true → Y f 0 ≠ 0 := fun f h h0 => by have := GY.p f 1 h; rw [k1, h0, zero_mul] at this; exact lt_irrefl _ this
  have o7 : ∀ f, off f 7 = true → Y f 1 ≠ 0 := fun f h h0 => by have := GY.p f 7 h; rw [k7, h0, zero_mul] at this; exact lt_irrefl _ this
  have o14 : ∀ f, off f 14 = true → Y f 2 ≠ 0 := fun f h h0 => by have := GY.p f 14 h; rw [k14, h0, zero_mul] at this; exact lt_irrefl _ this
  have o3 : ∀ f, off f 3 = true → Y f 3 ≠ 0 := fun f h h0 => by have := GY.p f 3 h; rw [k3, h0, zero_mul] at this; exact lt_irrefl _ this
  have o0 : ∀ f, off f 0 = true → Y f 4 ≠ 0 := fun f h h0 => by have := GY.p f 0 h; rw [k0, h0, zero_mul] at this; exact lt_irrefl _ this
  -- F7
  obtain ⟨x, hx⟩ : ∃ x, x = -(Y 57 1) / Y 57 0 := ⟨_, rfl⟩
  have a7 := o1 57 rfl
  have h71 : Y 57 1 = -(Y 57 0 * x) := by rw [hx]; field_simp; try ring
  have hx0 : x ≠ 0 := by
    intro h; rw [h] at h71; exact o7 57 rfl (by rw [h71]; ring)
  have h74 : Y 57 4 = Y 57 0 * (x - 1) := by
    have := z15 57 rfl
    rw [z14 57 rfl, z3 57 rfl, h71] at this; linarith
  have hx1 : x - 1 ≠ 0 := by
    intro h; rw [h] at h74; exact o0 57 rfl (by rw [h74]; ring)
  -- F10
  have a10 := o0 60 rfl
  obtain ⟨q, hq⟩ : ∃ q, q = -(Y 60 3) / Y 60 4 := ⟨_, rfl⟩
  have h103 : Y 60 3 = -(Y 60 4 * q) := by rw [hq]; field_simp; try ring
  -- F5
  have a5 := o1 55 rfl
  obtain ⟨t, ht⟩ : ∃ t, t = -(Y 55 0) / x := ⟨_, rfl⟩
  have ht0 : t ≠ 0 := by rw [ht]; exact div_ne_zero (neg_ne_zero.mpr a5) hx0
  have h50 : Y 55 0 = t * (-x) := by rw [ht]; field_simp; try ring
  obtain ⟨u, hu⟩ : ∃ u, u = x + Y 55 2 / (t * x) := ⟨_, rfl⟩
  have h52 : Y 55 2 = t * (x * (u - x)) := by rw [hu]; field_simp; try ring
  obtain ⟨C, hC⟩ : ∃ C, C = Y 55 1 / t - (x ^ 2 - x * u + x) := ⟨_, rfl⟩
  have h51 : Y 55 1 = t * (x ^ 2 - x * u + x + C) := by rw [hC]; field_simp; try ring
  -- F0, F3, F4
  have h32 : Y 53 4 = -(Y 53 2) := by
    have := z15 53 rfl
    rw [z1 53 rfl, z7 53 rfl, z3 53 rfl] at this; linarith
  have h41 : Y 54 1 = -(Y 54 0) := by
    have := z15 54 rfl
    rw [z14 54 rfl, z3 54 rfl, z0 54 rfl] at this; linarith
  -- v16
  have d4 := GY.z 54 16 rfl
  rw [Z.dot5, h41, z14 54 rfl, z3 54 rfl, z0 54 rfl] at d4
  have i1 : Y 16 1 = Y 16 0 := by
    have : Y 54 0 * (Y 16 0 - Y 16 1) = 0 := by linear_combination d4
    have := (mul_eq_zero.mp this).resolve_left (o1 54 rfl)
    linarith
  have d7 := GY.z 57 16 rfl
  rw [Z.dot5, h71, h74, z14 57 rfl, z3 57 rfl, i1] at d7
  have i4 : Y 16 4 = Y 16 0 := by
    have : Y 57 0 * (x - 1) * (Y 16 4 - Y 16 0) = 0 := by linear_combination d7
    have := (mul_eq_zero.mp this).resolve_left (mul_ne_zero a7 hx1)
    linarith
  have i2 : Y 16 2 ≠ 0 := by
    intro h0
    have := GY.p 50 16 rfl
    rw [Z.dot5, z1 50 rfl, z7 50 rfl, z3 50 rfl, z0 50 rfl, h0] at this
    simp at this
  refine ⟨x, q, Y 16 0 / Y 16 2, u, Y 16 3 / Y 16 2, C, GY, ⟨s0, n0, e0⟩, ⟨s1, n1, e1⟩, ⟨s3, n3, e3⟩, ⟨s7, n7, e7⟩, ⟨s14, n14, e14⟩, ⟨1, one_ne_zero, e15.trans (one_smul ℝ _).symm⟩,
    ⟨Y 57 0, a7, HubN.ext5 ?_ ?_ ?_ ?_ ?_⟩, ⟨Y 60 4, a10, HubN.ext5 ?_ ?_ ?_ ?_ ?_⟩, ⟨t, ht0, HubN.ext5 ?_ ?_ ?_ ?_ ?_⟩,
    ⟨Y 50 2, o14 50 rfl, HubN.ext5 ?_ ?_ ?_ ?_ ?_⟩, ⟨-(Y 53 2), neg_ne_zero.mpr (o14 53 rfl), HubN.ext5 ?_ ?_ ?_ ?_ ?_⟩, ⟨Y 54 0, o1 54 rfl, HubN.ext5 ?_ ?_ ?_ ?_ ?_⟩,
    ⟨Y 16 2, i2, HubN.ext5 ?_ ?_ ?_ ?_ ?_⟩⟩
  · simp
  · simp [h71]
  · simp [z14 57 rfl]
  · simp [z3 57 rfl]
  · simp [h74]
  · simp [z1 60 rfl]
  · simp [z7 60 rfl]
  · simp [z14 60 rfl]
  · simp [h103]
  · simp
  · simp [h50]
  · simp [h51]
  · simp [h52]
  · simp [z3 55 rfl]
  · simp [z0 55 rfl]
  · simp [z1 50 rfl]
  · simp [z7 50 rfl]
  · simp
  · simp [z3 50 rfl]
  · simp [z0 50 rfl]
  · simp [z1 53 rfl]
  · simp [z7 53 rfl]
  · simp
  · simp [z3 53 rfl]
  · simp [h32]
  · simp
  · simp [h41]
  · simp [z14 54 rfl]
  · simp [z3 54 rfl]
  · simp [z0 54 rfl]
  · simp; field_simp
  · simp [i1]; field_simp
  · simp
  · simp; field_simp
  · simp [i4]; field_simp

end T21
end PT4
#print axioms PT4.T21.raw
