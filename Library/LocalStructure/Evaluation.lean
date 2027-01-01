/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.TestRings
public import Library.LocalStructure.Helpers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
VALUES OVER A OF THE FUNCTIONS OF THE CLASS. A function f on a set Y of real points is a quotient p/q of real polynomials on Y with q(v0) ≠ 0; at an A-point z near v0 its value is the a with a q(z) = p(z). If each polynomial that is 0 on
Y is 0 at z (`van` of `Library/LocalStructure/Vanishing.lean`), the value is unique, its residue is f(v0), and it respects +, *, 1/f, constants and coordinates.
HAND PROOF. Uniqueness: from a q = p, a' q' = p' and f q = p, f q' = p' on Y, the polynomial p q' - p' q is 0 on Y, so p(z) q'(z) = p'(z) q(z); q(z), q'(z) have residues q(v0), q'(v0) ≠ 0, so they are units and a = a'. Residue: π(p(z)) = p(v0).
Sum and product: (p q' + p' q)/(q q') and (p p')/(q q'). Inverse of an f without zeros: q/p, with p(v0) = f(v0) q(v0) ≠ 0, and a is a unit.
FIDELITY. `Ev L Y v0 z f a`: a is the value at z of the function f on Y. `alg_ev`: the functions that have a value form a class `Alg` of `Library/Universal/Col.lean` (constants of ℚ, +, *, 1/f for f without zeros), so every coefficient of the engine has a value
(`col_P` of `Library/LocalStructure/Helpers.lean`, `EE_P'` of `Library/LocalStructure/Helpers.lean`). Hypotheses: v0 ∈ Y, π ∘ z = v0, and the transfer property of `Library/LocalStructure/Vanishing.lean`.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
Let Y be a set of real points and f a function on Y that is a quotient p/q of real polynomials with q(v0) not 0. Let z be a point over a test ring A with residue v0 such that each polynomial that is 0 on Y is 0 at z. Then f has one value at z (`Ev.uniq`). These functions are a class that holds the rational constants and is closed under sums, products and inverses of functions without zeros (`alg_ev`).
-/

/-! # Local structure: evaluation

An extract: this file holds only the declarations that the theorems of this repository use. -/

open MvPolynomial PT4.Topo
namespace PT4.LocSch

section

variable {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) {I : Type} (Y : Set (I → ℝ)) (v0 : I → ℝ) (z : I → A)
/-- a is the value at z of the function f on Y -/
def Ev (f : Y → ℝ) (a : A) : Prop :=
  ∃ p q : MvPolynomial I ℝ, eval v0 q ≠ 0 ∧ (∀ y : Y, f y * eval y.1 q = eval y.1 p) ∧ a * aeval z q = aeval z p

variable {L Y v0 z}
theorem pi_aeval (hz : ∀ i, L.π (z i) = v0 i) (p : MvPolynomial I ℝ) : L.π (aeval z p) = eval v0 p := by
  have k := congrArg (fun φ : MvPolynomial I ℝ →ₐ[ℝ] ℝ => φ p) (MvPolynomial.comp_aeval (R := ℝ) (f := z) L.π)
  simp only [AlgHom.comp_apply] at k
  have e : (fun i => L.π (z i)) = v0 := funext hz
  rw [k, e, ← MvPolynomial.coe_aeval_eq_eval]; rfl

theorem unit_aeval (hz : ∀ i, L.π (z i) = v0 i) {q : MvPolynomial I ℝ} (h : eval v0 q ≠ 0) : IsUnit (aeval z q) := L.unit (by rw [pi_aeval hz]; exact h)

theorem Ev.uniq (hz : ∀ i, L.π (z i) = v0 i) (hV : ∀ P : MvPolynomial I ℝ, (∀ y ∈ Y, eval y P = 0) → aeval z P = 0) {f : Y → ℝ} {a a' : A} (h : Ev Y v0 z f a) (h' : Ev Y v0 z f a') : a = a' := by
  obtain ⟨p, q, q0, e, e'⟩ := h
  obtain ⟨p', q', q0', k, k'⟩ := h'
  have Z := hV (p * q' - p' * q) fun y hy => by
    have a1 := e ⟨y, hy⟩; have a2 := k ⟨y, hy⟩
    simp only [map_sub, map_mul]
    rw [← a1, ← a2]; ring
  simp only [map_sub, map_mul] at Z
  have u := (unit_aeval hz q0).mul (unit_aeval hz q0')
  have : (a - a') * (aeval z q * aeval z q') = 0 := by linear_combination (aeval z q') * e' - (aeval z q) * k' + Z
  exact sub_eq_zero.1 (u.mul_left_eq_zero.1 this)

theorem Ev.res (hz : ∀ i, L.π (z i) = v0 i) (h0 : v0 ∈ Y) {f : Y → ℝ} {a : A} (h : Ev Y v0 z f a) : L.π a = f ⟨v0, h0⟩ := by
  obtain ⟨p, q, q0, e, e'⟩ := h
  have k := congrArg L.π e'
  rw [map_mul, pi_aeval hz, pi_aeval hz] at k
  have k' := e ⟨v0, h0⟩
  apply mul_right_cancel₀ q0
  rw [k, ← k']

theorem Ev.congr {f g : Y → ℝ} {a : A} (h : Ev Y v0 z f a) (e : ∀ y, f y = g y) : Ev Y v0 z g a := by
  obtain ⟨p, q, q0, k, k'⟩ := h
  exact ⟨p, q, q0, fun y => by rw [← e]; exact k y, k'⟩

theorem ev_coord (i : I) : Ev Y v0 z (fun y => y.1 i) (z i) :=
  ⟨X i, 1, by simp, fun y => by simp, by simp⟩

theorem ev_const (r : ℝ) : Ev Y v0 z (fun _ => r) (algebraMap ℝ A r) :=
  ⟨C r, 1, by simp, fun y => by simp, by simp⟩

theorem Ev.add {f g : Y → ℝ} {a b : A} (h : Ev Y v0 z f a) (h' : Ev Y v0 z g b) : Ev Y v0 z (fun y => f y + g y) (a + b) := by
  obtain ⟨p, q, q0, e, e'⟩ := h
  obtain ⟨p', q', q0', k, k'⟩ := h'
  refine ⟨p * q' + p' * q, q * q', by simp [q0, q0'], fun y => ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← e y, ← k y]; ring
  · simp only [map_add, map_mul]; linear_combination (aeval z q') * e' + (aeval z q) * k'

theorem Ev.mul {f g : Y → ℝ} {a b : A} (h : Ev Y v0 z f a) (h' : Ev Y v0 z g b) : Ev Y v0 z (fun y => f y * g y) (a * b) := by
  obtain ⟨p, q, q0, e, e'⟩ := h
  obtain ⟨p', q', q0', k, k'⟩ := h'
  refine ⟨p * p', q * q', by simp [q0, q0'], fun y => ?_, ?_⟩
  · simp only [map_mul]; rw [← e y, ← k y]; ring
  · simp only [map_mul]; linear_combination (b * aeval z q') * e' + (aeval z p) * k'

theorem Ev.inv (hz : ∀ i, L.π (z i) = v0 i) (h0 : v0 ∈ Y) {f : Y → ℝ} {a : A} (nz : ∀ y, f y ≠ 0) (h : Ev Y v0 z f a) : Ev Y v0 z (fun y => (f y)⁻¹) (Ring.inverse a) := by
  have r := h.res hz h0
  obtain ⟨p, q, q0, e, e'⟩ := h
  have hu : IsUnit a := L.unit (by rw [r]; exact nz _)
  refine ⟨q, p, ?_, fun y => ?_, ?_⟩
  · have := e ⟨v0, h0⟩; simp only at this; rw [← this]; exact mul_ne_zero (nz _) q0
  · rw [← e y, ← mul_assoc, inv_mul_cancel₀ (nz y), one_mul]
  · rw [← e', ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- THE FUNCTIONS WITH A VALUE AT z FORM A CLASS -/
theorem alg_ev (hz : ∀ i, L.π (z i) = v0 i) (h0 : v0 ∈ Y) : Alg fun f : Y → ℝ => ∃ a, Ev Y v0 z f a := by
  refine ⟨fun q => ⟨_, ev_const (q : ℝ)⟩, ?_, ?_, ?_⟩
  · rintro f g ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨_, ha.add hb⟩
  · rintro f g ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨_, ha.mul hb⟩
  · rintro f n ⟨a, ha⟩; exact ⟨_, ha.inv hz h0 n⟩

end

end PT4.LocSch
