/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridLayout.Definitions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Caps with free row distances

`chordB` is the chord cap with the distances 1 and B in the rows, `squareB` is the translate by h of the square cap with the distances b₁, b₂, b₃ in the rows. The named cells are in the rim. -/

namespace PT4.LocSys

open PT4.Arith (Ell)

/-- the chord cap for {x₁, x₂}, {x₃, x₄} with the row distances 1 and B:
(x-c)^2 - (x₄-c)^2 + δ/(B^2-1) ((z-d)^2 - B^2), where c = (x₁+x₂)/2 and δ = (x₂-c)^2 - (x₄-c)^2 -/
noncomputable def chordB (x₁ x₂ x₄ d B : ℝ) : Ell :=
  ⟨1, ((x₂ - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2) / (B ^ 2 - 1),
    (x₄ - (x₁ + x₂) / 2) ^ 2 + ((x₂ - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2) / (B ^ 2 - 1) * B ^ 2, (x₁ + x₂) / 2, d⟩

theorem chordB_F (x₁ x₂ x₄ d B x z : ℝ) : (chordB x₁ x₂ x₄ d B).F x z =
    (x - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2 + ((x₂ - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2) / (B ^ 2 - 1) * ((z - d) ^ 2 - B ^ 2) := by
  simp only [chordB, Ell.F]; ring

/-- b₁ = |μ^2 - 2μν - ν^2| -/
def b1 (μ ν : ℤ) : ℤ := |μ ^ 2 - 2 * μ * ν - ν ^ 2|
/-- b₂ = μ^2 + ν^2 -/
def b2 (μ ν : ℤ) : ℤ := μ ^ 2 + ν ^ 2
/-- b₃ = μ^2 + 2μν - ν^2 -/
def b3 (μ ν : ℤ) : ℤ := μ ^ 2 + 2 * μ * ν - ν ^ 2
/-- e = 4μν(μ^2 - ν^2) -/
def eN (μ ν : ℤ) : ℤ := 4 * μ * ν * (μ ^ 2 - ν ^ 2)

/-- the numbers b₁, b₂, b₃ and e: 0 < b₁ < b₂ < b₃ and b₂^2 - b₁^2 = b₃^2 - b₂^2 = e -/
theorem b_facts {μ ν : ℤ} (h0 : 0 < ν) (h1 : 2 * ν < μ) (h2 : μ < 3 * ν) :
    0 < b1 μ ν ∧ b1 μ ν < b2 μ ν ∧ b2 μ ν < b3 μ ν ∧ b2 μ ν ^ 2 - b1 μ ν ^ 2 = eN μ ν ∧ b3 μ ν ^ 2 - b2 μ ν ^ 2 = eN μ ν ∧ 0 < eN μ ν := by
  have hμ : 0 < μ := by linarith
  have e1 : b2 μ ν ^ 2 - b1 μ ν ^ 2 = eN μ ν := by simp only [b1, b2, eN, sq_abs]; ring
  refine ⟨abs_pos.2 fun h => ?_, ?_, ?_, e1, by simp only [b2, b3, eN]; ring, ?_⟩
  · -- (μ-ν)^2 = 2 ν^2 is impossible
    have h' : (μ - ν) ^ 2 = 2 * ν ^ 2 := by linear_combination h
    have k : (((μ - ν : ℤ) : ℝ) / ν) ^ 2 = 2 := by
      have : (ν : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      rw [div_pow, div_eq_iff (by positivity)]; exact_mod_cast h'
    have nn : (0 : ℝ) ≤ ((μ - ν : ℤ) : ℝ) / ν := div_nonneg (by exact_mod_cast (by linarith : 0 ≤ μ - ν)) (by exact_mod_cast h0.le)
    exact irrational_sqrt_two ⟨((μ - ν : ℤ) : ℚ) / (ν : ℚ), by rw [← k, Real.sqrt_sq nn]; push_cast; rfl⟩
  · simp only [b1, b2]; rw [abs_lt]; constructor <;> nlinarith [mul_pos h0 h0, mul_pos hμ hμ, mul_pos hμ h0]
  · simp only [b2, b3]; nlinarith [mul_pos h0 h0]
  · simp only [eN]; exact mul_pos (mul_pos (by linarith) h0) (by nlinarith)

/-- the translate by h of the square cap for p with the row distances b₁, b₂, b₃; here r = p^2/2 and Δ = (p+2)(r-p):
(e/Δ)((x-h-r/2)^2 - (r/2+1)^2) + (z-d)^2 - b₂^2 -/
noncomputable def squareB (p h d : ℝ) (μ ν : ℤ) : Ell :=
  ⟨eN μ ν / ((p + 2) * (p ^ 2 / 2 - p)), 1, eN μ ν / ((p + 2) * (p ^ 2 / 2 - p)) * (p ^ 2 / 2 / 2 + 1) ^ 2 + (b2 μ ν : ℝ) ^ 2, h + p ^ 2 / 2 / 2, d⟩

theorem squareB_F (p h d x z : ℝ) (μ ν : ℤ) : (squareB p h d μ ν).F x z =
    eN μ ν / ((p + 2) * (p ^ 2 / 2 - p)) * ((x - h - p ^ 2 / 2 / 2) ^ 2 - (p ^ 2 / 2 / 2 + 1) ^ 2) + (z - d) ^ 2 - (b2 μ ν : ℝ) ^ 2 := by
  simp only [squareB, Ell.F]; ring

theorem delta_pos {p : ℝ} (hp : 2 < p) : 0 < (p + 2) * (p ^ 2 / 2 - p) := mul_pos (by linarith) (by nlinarith)

section chord
variable {x₁ x₂ x₃ x₄ d B : ℝ}

theorem chord_pos (h13 : x₁ < x₃) (h34 : x₃ < x₄) (hs : x₁ + x₂ = x₃ + x₄) : 0 < (x₂ - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2 := by
  have e : (x₂ - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2 = (x₂ - x₄) * (x₄ - x₁) := by ring
  rw [e]; exact mul_pos (by linarith) (by linarith)

/-- the eight named cells of the chord cap are in the rim -/
theorem chordB_named (hs : x₁ + x₂ = x₃ + x₄) (hB : 1 < B) : ∀ x z, ((x = x₁ ∨ x = x₂) ∧ (z = d + 1 ∨ z = d - 1)) ∨ ((x = x₃ ∨ x = x₄) ∧ (z = d + B ∨ z = d - B)) →
    (chordB x₁ x₂ x₄ d B).F x z = 0 := by
  have hB' : B ^ 2 - 1 ≠ 0 := by nlinarith
  have e3 : x₃ = x₁ + x₂ - x₄ := by linarith
  rintro x z (⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩) <;> rw [chordB_F] <;> try rw [e3]
  all_goals field_simp; ring

/-- (x₃, d) is in the hole -/
theorem chordB_hole (h13 : x₁ < x₃) (h34 : x₃ < x₄) (hs : x₁ + x₂ = x₃ + x₄) (hB : 1 < B) : (chordB x₁ x₂ x₄ d B).F x₃ d < 0 := by
  have hB' : 0 < B ^ 2 - 1 := by nlinarith
  have k := mul_pos (div_pos (chord_pos h13 h34 hs) hB') (by positivity : 0 < B ^ 2)
  have e3 : x₃ = x₁ + x₂ - x₄ := by linarith
  have e : (chordB x₁ x₂ x₄ d B).F x₃ d = -(((x₂ - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2) / (B ^ 2 - 1) * B ^ 2) := by rw [chordB_F, e3]; ring
  rw [e]; linarith

end chord

section square
variable {p h d : ℝ} {μ ν : ℤ}

/-- the eight named cells of the square cap are in the rim -/
theorem squareB_named (hp : 2 < p) (h0 : 0 < ν) (h1 : 2 * ν < μ) (h2 : μ < 3 * ν) : ∀ x z,
    ((x = h - 1 ∨ x = h + p ^ 2 / 2 + 1) ∧ (z = d + b2 μ ν ∨ z = d - b2 μ ν)) ∨ (x = h + p + 1 ∧ (z = d + b3 μ ν ∨ z = d - b3 μ ν)) ∨
      (x = h + 1 - p ∧ (z = d + b1 μ ν ∨ z = d - b1 μ ν)) → (squareB p h d μ ν).F x z = 0 := by
  obtain ⟨-, -, -, e1, e2, -⟩ := b_facts h0 h1 h2
  have e1' : (b2 μ ν : ℝ) ^ 2 - (b1 μ ν : ℝ) ^ 2 = eN μ ν := by exact_mod_cast e1
  have e2' : (b3 μ ν : ℝ) ^ 2 - (b2 μ ν : ℝ) ^ 2 = eN μ ν := by exact_mod_cast e2
  have hΔ := (delta_pos hp).ne'
  have key : ∀ t : ℝ, eN μ ν / ((p + 2) * (p ^ 2 / 2 - p)) * (t * ((p + 2) * (p ^ 2 / 2 - p))) = t * eN μ ν := fun t => by field_simp
  have a : ∀ x : ℝ, (x = h - 1 ∨ x = h + p ^ 2 / 2 + 1) → (x - h - p ^ 2 / 2 / 2) ^ 2 - (p ^ 2 / 2 / 2 + 1) ^ 2 = 0 * ((p + 2) * (p ^ 2 / 2 - p)) := by rintro x (rfl | rfl) <;> ring
  have b : (h + p + 1 - h - p ^ 2 / 2 / 2) ^ 2 - (p ^ 2 / 2 / 2 + 1) ^ 2 = (-1) * ((p + 2) * (p ^ 2 / 2 - p)) := by ring
  have c : (h + 1 - p - h - p ^ 2 / 2 / 2) ^ 2 - (p ^ 2 / 2 / 2 + 1) ^ 2 = 1 * ((p + 2) * (p ^ 2 / 2 - p)) := by ring
  rintro x z (⟨hx, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> rw [squareB_F]
  · rw [a x hx, key]; ring
  · rw [a x hx, key]; ring
  · rw [b, key]; linear_combination e2'
  · rw [b, key]; linear_combination e2'
  · rw [c, key]; linear_combination -e1'
  · rw [c, key]; linear_combination -e1'

/-- (h+p+1, d) is in the hole -/
theorem squareB_hole (hp : 2 < p) (h0 : 0 < ν) (h1 : 2 * ν < μ) (h2 : μ < 3 * ν) : (squareB p h d μ ν).F (h + p + 1) d < 0 := by
  obtain ⟨-, -, -, -, -, e0⟩ := b_facts h0 h1 h2
  have hΔ := (delta_pos hp).ne'
  have e0' : (0 : ℝ) < eN μ ν := by exact_mod_cast e0
  have e : (squareB p h d μ ν).F (h + p + 1) d = -(eN μ ν : ℝ) - (b2 μ ν : ℝ) ^ 2 := by
    rw [squareB_F]; field_simp; ring
  rw [e]; nlinarith [sq_nonneg (b2 μ ν : ℝ)]

end square

end PT4.LocSys
