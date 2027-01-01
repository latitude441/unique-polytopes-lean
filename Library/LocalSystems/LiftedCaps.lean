/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalSystems.Caps
public import Library.LocalStructure.IntegerFaces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Arithmetic with lifted caps over a local ring

HAND PROOF. (a) Let F = f + g be a lift and φ the linear part of f. The coefficient of y in φ has the residue 1, so it is a unit. The rows d+1 (or d-1) and d+B (or d-B) give φ(α₂ - α₁) = 0 and φ(α₄ - α₃) = 0. The first coordinate of both differences is a unit, so the two differences are multiples of
each other. Conversely let φ(x,y) = y - s x be 0 at both differences and m = (φ(α₁) - φ(α₃))/(B^2-1); then φ - φ(α₃) + m((z-d)^2 - B^2) is 0 at the eight cells and has the residue w. For good columns the slopes are x₁'+x₂' and x₃'+x₄'.
(b) The determinant of (α_{s+1} - α_{j-1}, α_s - α_j) is a polynomial of degree 2 in j that is 0 for three different integers. Differences of different integers are units, so its three coefficients are 0: a₁ = a+1, b₁ = b+2a+1 and 2(b-a^2) = 0.
(c) α_x and (t, t^2) are both on the line through α_y with the slope t+y' and on the line through α_ȳ with the slope t+ȳ'; y'-ȳ' is a unit.
(d) Let h = 0. The rows of the lift give f(α₋₁) = f(α_{r+1}), so f = l(y - r'x) + const, l a unit, and g = m(z-d)^2 + const. With k(t) = t^2 - r't: l(k(p'+1) - k(-1)) = -me and l(k(1-p') - k(-1)) = me; the sum is l(2p'^2 - 4r') = 0. Conversely l = e/Δ and m = l(k(1-p')-k(-1))/e give a lift. For
general h the function is written in x-h.

FIDELITY. `Lifts L cols rows α w` is the printed condition (eq:lift) for one cap w: there is F = f+g over A with the residue w and with f(α_x)+g(z) = 0 at all rim cells (x,z) of w with x a column and z a row. "All caps have only their named rim cells" is the hypothesis `named`. The columns and rows are arbitrary sets of real
numbers that contain the named ones. "Multiples of each other" is stated with the two factors. -/

namespace PT4.LocSys

open PT4.Arith (Ell) 
open PT4.LocSch

section
variable {A : Type} [CommRing A] [Algebra ℝ A]

/-- the value f(α) + g(z) of the function F = F₀ + F₁x + F₂x² + F₃z + F₄z² at the point α of A² and the real row z -/
def evA (F : Fin 5 → A) (α : A × A) (z : ℝ) : A := F 0 + F 1 * α.1 + F 2 * α.2 + F 3 * algebraMap ℝ A z + F 4 * algebraMap ℝ A z ^ 2

/-- THE PRINTED CONDITION (eq:lift) FOR ONE CAP: the cap w can be lifted -/
def Lifts (L : Loc A) (cols rows : Set ℝ) (α : ℝ → A × A) (w : Ell) : Prop :=
  ∃ F : Fin 5 → A, L.pv F = w.vec ∧ ∀ x ∈ cols, ∀ z ∈ rows, w.F x z = 0 → evA F (α x) z = 0

/-- α_x has the residue (x, x²) -/
def ResP (L : Loc A) (α : ℝ → A × A) (x : ℝ) : Prop := L.π (α x).1 = x ∧ L.π (α x).2 = x ^ 2

/-- the column x is good with the value x' -/
def Good (α : ℝ → A × A) (x : ℝ) (x' : A) : Prop := α x = (x', x' ^ 2)

/-- two vectors of A² are multiples of each other -/
def Mult (u v : A × A) : Prop := (∃ t : A, u = t • v) ∧ ∃ t : A, v = t • u

theorem mult_iff {u v : A × A} (hu : IsUnit u.1) (hv : IsUnit v.1) : Mult u v ↔ u.1 * v.2 = u.2 * v.1 := by
  obtain ⟨a, ha⟩ := hu.exists_left_inv
  obtain ⟨b, hb⟩ := hv.exists_left_inv
  constructor
  · rintro ⟨⟨t, rfl⟩, -⟩; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · intro h
    refine ⟨⟨u.1 * b, Prod.ext ?_ ?_⟩, ⟨v.1 * a, Prod.ext ?_ ?_⟩⟩ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination -u.1 * hb
    · linear_combination -u.2 * hb - b * h
    · linear_combination -v.1 * ha
    · linear_combination -v.2 * ha + a * h

theorem pi_ne {L : Loc A} {x y : A} (h : L.π x ≠ L.π y) : IsUnit (x - y) := L.unit (by rw [map_sub]; exact sub_ne_zero.2 h)

/-- LEMMA (a), first part. Printed words: "Let all caps have only their named rim cells. The cap (eq:chordB) can be lifted if and only if α_{x2} - α_{x1} and α_{x4} - α_{x3} are multiples of each other."
HAND PROOF. See the heading. FIDELITY. See the heading. -/
theorem chord_lift (L : Loc A) {cols rows : Set ℝ} {α : ℝ → A × A} {x₁ x₂ x₃ x₄ d B : ℝ} (h13 : x₁ < x₃) (h34 : x₃ < x₄) (hs : x₁ + x₂ = x₃ + x₄) (hB : 1 < B)
    (c₁ : x₁ ∈ cols) (c₂ : x₂ ∈ cols) (c₃ : x₃ ∈ cols) (c₄ : x₄ ∈ cols) (r₁ : d + 1 ∈ rows) (r₂ : d + B ∈ rows)
    (e₁ : ResP L α x₁) (e₂ : ResP L α x₂) (e₃ : ResP L α x₃) (e₄ : ResP L α x₄)
    (named : ∀ x ∈ cols, ∀ z ∈ rows, (chordB x₁ x₂ x₄ d B).F x z = 0 → ((x = x₁ ∨ x = x₂) ∧ (z = d + 1 ∨ z = d - 1)) ∨ ((x = x₃ ∨ x = x₄) ∧ (z = d + B ∨ z = d - B))) :
    Lifts L cols rows α (chordB x₁ x₂ x₄ d B) ↔ Mult (α x₂ - α x₁) (α x₄ - α x₃) := by
  have hB' : B ^ 2 - 1 ≠ 0 := by nlinarith
  have u1 : IsUnit (α x₂ - α x₁).1 := pi_ne (by rw [e₁.1, e₂.1]; linarith)
  have u2 : IsUnit (α x₄ - α x₃).1 := pi_ne (by rw [e₃.1, e₄.1]; linarith)
  rw [mult_iff u1 u2]
  constructor
  · rintro ⟨F, hF, h⟩
    have n := chordB_named (d := d) hs hB
    have a1 := h x₁ c₁ _ r₁ (n _ _ (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩))
    have a2 := h x₂ c₂ _ r₁ (n _ _ (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩))
    have a3 := h x₃ c₃ _ r₂ (n _ _ (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
    have a4 := h x₄ c₄ _ r₂ (n _ _ (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩))
    have uF : IsUnit (F 2) := L.unit (by rw [show L.π (F 2) = 1 from congrFun hF 2]; exact one_ne_zero)
    simp only [evA] at a1 a2 a3 a4
    refine uF.mul_left_cancel ?_
    simp only [Prod.fst_sub, Prod.snd_sub]
    linear_combination ((α x₂).1 - (α x₁).1) * (a4 - a3) - ((α x₄).1 - (α x₃).1) * (a2 - a1)
  · intro h
    obtain ⟨b, hb⟩ := u1.exists_left_inv
    set s := b * (α x₂ - α x₁).2 with hs'
    have s1 : (α x₂).2 - (α x₁).2 = s * ((α x₂).1 - (α x₁).1) := by
      have : (α x₂ - α x₁).2 = s * (α x₂ - α x₁).1 := by rw [hs']; linear_combination -(α x₂ - α x₁).2 * hb
      exact this
    have s2 : (α x₄).2 - (α x₃).2 = s * ((α x₄).1 - (α x₃).1) := by
      have : (α x₄ - α x₃).2 = s * (α x₄ - α x₃).1 := by rw [hs']; linear_combination -(α x₄ - α x₃).2 * hb + b * h
      exact this
    have πs : L.π s = x₁ + x₂ := by
      have := congrArg L.π s1
      rw [map_sub, map_mul, map_sub, e₁.1, e₁.2, e₂.1, e₂.2] at this
      have ne : x₂ - x₁ ≠ 0 := by linarith
      exact mul_right_cancel₀ ne (by linear_combination -this)
    set i := algebraMap ℝ A (B ^ 2 - 1)⁻¹ with hi
    have hi1 : i * (algebraMap ℝ A B ^ 2 - 1) = 1 := by rw [hi, ← map_pow, ← map_one (algebraMap ℝ A), ← map_sub, ← map_mul, inv_mul_cancel₀ hB', map_one]
    have πi : L.π i = (B ^ 2 - 1)⁻¹ := by simp [hi]
    set φ : A × A → A := fun a => a.2 - s * a.1 with hφ
    set m := (φ (α x₁) - φ (α x₃)) * i with hm
    have πm : L.π m = ((x₂ - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2) / (B ^ 2 - 1) := by
      rw [hm, hφ]; simp only [map_mul, map_sub, πi, πs, e₁.1, e₁.2, e₃.1, e₃.2]
      rw [div_eq_mul_inv]; congr 1
      have e3 : x₃ = x₁ + x₂ - x₄ := by linarith
      rw [e3]; ring
    set D := algebraMap ℝ A d with hD
    set β := algebraMap ℝ A B with hβ
    refine ⟨![-φ (α x₃) + m * (D ^ 2 - β ^ 2), -s, 1, -2 * m * D, m], ?_, fun x hx z hz h0 => ?_⟩
    · funext k
      have πβ : L.π β = B := by simp [hβ]
      have πD : L.π D = d := by simp [hD]
      have e3 : x₃ = x₁ + x₂ - x₄ := by linarith
      fin_cases k
      · show L.π (-φ (α x₃) + m * (D ^ 2 - β ^ 2)) = (chordB x₁ x₂ x₄ d B).la * (chordB x₁ x₂ x₄ d B).c ^ 2 + (chordB x₁ x₂ x₄ d B).mu * (chordB x₁ x₂ x₄ d B).d ^ 2 - (chordB x₁ x₂ x₄ d B).rho
        rw [hφ]; simp only [map_add, map_neg, map_mul, map_sub, map_pow, πm, πβ, πD, πs, e₃.1, e₃.2, chordB]
        rw [e3]; ring
      · show L.π (-s) = _
        rw [map_neg, πs]; simp [chordB, Ell.vec]; ring
      · show L.π 1 = _
        rw [map_one]; simp [chordB, Ell.vec]
      · show L.π (-2 * m * D) = _
        simp only [map_mul, map_neg, map_ofNat, πm, πD]; simp [chordB, Ell.vec]
      · show L.π m = _
        rw [πm]; simp [chordB, Ell.vec]
    · have hh : φ (α x₁) - φ (α x₃) = m * (β ^ 2 - 1) := by rw [hm]; linear_combination -(φ (α x₁) - φ (α x₃)) * hi1
      simp only [hφ] at hh
      simp only [evA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hφ]
      rcases named x hx z hz h0 with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;> simp only [map_add, map_sub, map_one, ← hD, ← hβ]
      · linear_combination hh
      · linear_combination hh
      · linear_combination hh + s1
      · linear_combination hh + s1
      · ring
      · ring
      · linear_combination s2
      · linear_combination s2

/-- LEMMA (a), second part. Printed words: "If the four columns are good, this means x₁'+x₂' = x₃'+x₄'."
HAND PROOF. The difference of (x₂', x₂'²) and (x₁', x₁'²) is (x₂'-x₁')(1, x₁'+x₂'), and x₂'-x₁' is a unit. -/
theorem good_mult (L : Loc A) {α : ℝ → A × A} {x₁ x₂ x₃ x₄ : ℝ} {y₁ y₂ y₃ y₄ : A} (h12 : x₁ ≠ x₂) (h34 : x₃ ≠ x₄)
    (e₁ : ResP L α x₁) (e₂ : ResP L α x₂) (e₃ : ResP L α x₃) (e₄ : ResP L α x₄) (g₁ : Good α x₁ y₁) (g₂ : Good α x₂ y₂) (g₃ : Good α x₃ y₃) (g₄ : Good α x₄ y₄) :
    Mult (α x₂ - α x₁) (α x₄ - α x₃) ↔ y₁ + y₂ = y₃ + y₄ := by
  have u1 : IsUnit (α x₂ - α x₁).1 := pi_ne (by rw [e₁.1, e₂.1]; exact h12.symm)
  have u2 : IsUnit (α x₄ - α x₃).1 := pi_ne (by rw [e₃.1, e₄.1]; exact h34.symm)
  rw [mult_iff u1 u2]
  rw [g₁, g₂] at u1 ⊢; rw [g₃, g₄] at u2 ⊢
  simp only [Prod.fst_sub, Prod.snd_sub] at u1 u2 ⊢
  constructor
  · intro h; exact (u1.mul u2).mul_left_cancel (by linear_combination -h)
  · intro h; linear_combination -(y₂ - y₁) * (y₄ - y₃) * h

/-- LEMMA (b). Printed words: "If s is not an integer, and the caps for {j-1,s+1},{j,s} can be lifted for three integers j<s, then there is s' ∈ A such that s and s+1 are good with the values s' and s'+1."
HAND PROOF. See the heading. FIDELITY. Part (a) says when these caps can be lifted; this is the hypothesis `h` for the three integers j 0, j 1, j 2 (`new_good` below has the caps themselves). The integer columns have the points (k, k²). -/
theorem new_mult (L : Loc A) {α : ℝ → A × A} {s : ℝ} (j : Fin 3 → ℤ) (hj : Function.Injective j) (hs : ∀ k, (j k : ℝ) < s)
    (int : ∀ k, Good α (j k) (algebraMap ℝ A (j k)) ∧ Good α ((j k : ℝ) - 1) (algebraMap ℝ A (j k - 1)))
    (e : ResP L α s) (e' : ResP L α (s + 1)) (h : ∀ k, Mult (α (s + 1) - α ((j k : ℝ) - 1)) (α s - α (j k))) :
    ∃ s' : A, Good α s s' ∧ Good α (s + 1) (s' + 1) := by
  obtain ⟨a, b, hab⟩ : ∃ a b, α s = (a, b) := ⟨_, _, rfl⟩
  obtain ⟨a₁, b₁, hab₁⟩ : ∃ a b, α (s + 1) = (a, b) := ⟨_, _, rfl⟩
  have q : ∀ k, (a + 1 - a₁) * algebraMap ℝ A (j k) ^ 2 + (b₁ - b - 2 * a - 1) * algebraMap ℝ A (j k) + (a₁ * b + b - a * b₁ + a) = 0 := fun k => by
    have gk : L.π (algebraMap ℝ A (j k)) = j k := by simp
    have gk' : L.π (algebraMap ℝ A ((j k : ℝ) - 1)) = j k - 1 := by simp
    have := (mult_iff (pi_ne (by rw [e'.1, (int k).2]; show _ ≠ L.π (algebraMap ℝ A ((j k : ℝ) - 1)); rw [gk']; linarith [hs k]))
      (pi_ne (by rw [e.1, (int k).1]; show _ ≠ L.π (algebraMap ℝ A (j k)); rw [gk]; linarith [hs k]))).1 (h k)
    rw [(int k).1, (int k).2, hab, hab₁] at this
    simp only [Prod.fst_sub, Prod.snd_sub, map_sub, map_one] at this
    linear_combination this
  have dj : ∀ k l, k ≠ l → IsUnit (algebraMap ℝ A (j k) - algebraMap ℝ A (j l)) := fun k l hkl => pi_ne (L := L) (by simpa using fun q => hkl (hj (by exact_mod_cast q)))
  have q0 := q 0; have q1 := q 1; have q2 := q 2
  set J0 := algebraMap ℝ A (j 0); set J1 := algebraMap ℝ A (j 1); set J2 := algebraMap ℝ A (j 2)
  have u01 := dj 0 1 (by decide); have u02 := dj 0 2 (by decide); have u12 := dj 1 2 (by decide)
  have k1 : (a + 1 - a₁) * (J0 + J1) + (b₁ - b - 2 * a - 1) = 0 := u01.mul_left_cancel (by linear_combination q0 - q1)
  have k2 : (a + 1 - a₁) * (J0 + J2) + (b₁ - b - 2 * a - 1) = 0 := u02.mul_left_cancel (by linear_combination q0 - q2)
  have c2 : a + 1 - a₁ = 0 := u12.mul_left_cancel (by linear_combination k1 - k2)
  have c1 : b₁ - b - 2 * a - 1 = 0 := by linear_combination k1 - (J0 + J1) * c2
  have c0 : a₁ * b + b - a * b₁ + a = 0 := by linear_combination q0 - J0 ^ 2 * c2 - J0 * c1
  have ha : a₁ = a + 1 := by linear_combination -c2
  have hb₁ : b₁ = b + 2 * a + 1 := by linear_combination c1
  have two : IsUnit (algebraMap ℝ A 2) := (isUnit_iff_ne_zero.2 two_ne_zero).map _
  have hb : b = a ^ 2 := two.mul_left_cancel (by rw [ha, hb₁] at c0; simp only [map_ofNat]; linear_combination c0)
  exact ⟨a, by rw [Good, hab, hb], by rw [Good, hab₁, ha, hb₁, hb]; congr 1; ring⟩

/-- LEMMA (c). Printed words: "Lemma [arithmetic](c) holds for values in A." That part reads: "Let x be a column, and let y,y₁,y₂ and ȳ,ȳ₁,ȳ₂ be good columns with y≠ȳ, x+y=y₁+y₂ and x+ȳ=ȳ₁+ȳ₂. Take the chord caps for {x,y},{y₁,y₂} and for {x,ȳ},{ȳ₁,ȳ₂}. If y₁'+y₂'-y'=ȳ₁'+ȳ₂'-ȳ', then x is good with this value."
HAND PROOF. See the heading. FIDELITY. The caps enter by part (a): the differences for the two pairs of each cap are multiples of each other (`sum_good` below has the caps themselves). -/
theorem sum_mult (L : Loc A) {α : ℝ → A × A} {x y y₁ y₂ z z₁ z₂ : ℝ} {y' y₁' y₂' z' z₁' z₂' : A} (hyz : y ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hy : y₁ ≠ y₂) (hz : z₁ ≠ z₂)
    (ex : ResP L α x) (ey : ResP L α y) (ey₁ : ResP L α y₁) (ey₂ : ResP L α y₂) (ez : ResP L α z) (ez₁ : ResP L α z₁) (ez₂ : ResP L α z₂)
    (gy : Good α y y') (gy₁ : Good α y₁ y₁') (gy₂ : Good α y₂ y₂') (gz : Good α z z') (gz₁ : Good α z₁ z₁') (gz₂ : Good α z₂ z₂')
    (h : Mult (α x - α y) (α y₂ - α y₁)) (h' : Mult (α x - α z) (α z₂ - α z₁)) (e : y₁' + y₂' - y' = z₁' + z₂' - z') : Good α x (y₁' + y₂' - y') := by
  have ux : IsUnit (α x - α y).1 := pi_ne (by rw [ex.1, ey.1]; exact hxy)
  have ux' : IsUnit (α x - α z).1 := pi_ne (by rw [ex.1, ez.1]; exact hxz)
  have uy : IsUnit (α y₂ - α y₁).1 := pi_ne (by rw [ey₂.1, ey₁.1]; exact hy.symm)
  have uz : IsUnit (α z₂ - α z₁).1 := pi_ne (by rw [ez₂.1, ez₁.1]; exact hz.symm)
  have k := (mult_iff ux uy).1 h
  have k' := (mult_iff ux' uz).1 h'
  have uyz : IsUnit (y' - z') := by
    have := pi_ne (L := L) (x := (α y).1) (y := (α z).1) (by rw [ey.1, ez.1]; exact hyz); rwa [gy, gz] at this
  rw [gy, gy₁, gy₂] at k; rw [gz, gz₁, gz₂] at k'
  rw [gy₁, gy₂] at uy; rw [gz₁, gz₂] at uz
  simp only [Prod.fst_sub, Prod.snd_sub] at k k' uy uz
  obtain ⟨a, b⟩ : ∃ t, t = y₁' + y₂' - y' := ⟨_, rfl⟩
  have l1 : (α x).2 - y' ^ 2 = (a + y') * ((α x).1 - y') := uy.mul_left_cancel (by rw [b]; linear_combination -k)
  have l2 : (α x).2 - z' ^ 2 = (a + z') * ((α x).1 - z') := uz.mul_left_cancel (by rw [b, e]; linear_combination -k')
  have x1 : (α x).1 = a := uyz.mul_left_cancel (by linear_combination l2 - l1)
  rw [← b]
  exact Prod.ext x1 (by show (α x).2 = a ^ 2; linear_combination l1 + (a + y') * x1)

/-- LEMMA (d). Printed words: "Let h+r+1, h+p+1, h+1-p be good with the values h+r'+1, h+p'+1, h+1-p'. The translate of (eq:squareB) by h can be lifted if and only if r' = ½p'²."
HAND PROOF. See the heading. FIDELITY. See the heading; h is an integer column number, so the column h-1 is the integer column with the point (h-1, (h-1)²). -/
theorem square_lift (L : Loc A) {cols rows : Set ℝ} {α : ℝ → A × A} {p h d : ℝ} {μ ν : ℤ} {p' r' : A} (hp : 2 < p) (h0 : 0 < ν) (h1 : 2 * ν < μ) (h2 : μ < 3 * ν)
    (c₁ : h - 1 ∈ cols) (c₂ : h + p ^ 2 / 2 + 1 ∈ cols) (c₃ : h + p + 1 ∈ cols) (c₄ : h + 1 - p ∈ cols)
    (r₁ : d + b1 μ ν ∈ rows) (r₂ : d + b2 μ ν ∈ rows) (r₂' : d - b2 μ ν ∈ rows) (r₃ : d + b3 μ ν ∈ rows)
    (πp : L.π p' = p) (πr : L.π r' = p ^ 2 / 2)
    (g₁ : Good α (h - 1) (algebraMap ℝ A (h - 1))) (g₂ : Good α (h + p ^ 2 / 2 + 1) (algebraMap ℝ A h + r' + 1)) (g₃ : Good α (h + p + 1) (algebraMap ℝ A h + p' + 1)) (g₄ : Good α (h + 1 - p) (algebraMap ℝ A h + 1 - p'))
    (named : ∀ x ∈ cols, ∀ z ∈ rows, (squareB p h d μ ν).F x z = 0 →
      ((x = h - 1 ∨ x = h + p ^ 2 / 2 + 1) ∧ (z = d + b2 μ ν ∨ z = d - b2 μ ν)) ∨ (x = h + p + 1 ∧ (z = d + b3 μ ν ∨ z = d - b3 μ ν)) ∨
      (x = h + 1 - p ∧ (z = d + b1 μ ν ∨ z = d - b1 μ ν))) :
    Lifts L cols rows α (squareB p h d μ ν) ↔ r' = algebraMap ℝ A (1 / 2) * p' ^ 2 := by
  obtain ⟨-, -, -, e1, e2, e0⟩ := b_facts h0 h1 h2
  have e1R : (b1 μ ν : ℝ) ^ 2 = (b2 μ ν : ℝ) ^ 2 - eN μ ν := by have : (b2 μ ν : ℝ) ^ 2 - (b1 μ ν : ℝ) ^ 2 = eN μ ν := by exact_mod_cast e1
                                                                linarith
  have e2R : (b3 μ ν : ℝ) ^ 2 = (b2 μ ν : ℝ) ^ 2 + eN μ ν := by have : (b3 μ ν : ℝ) ^ 2 - (b2 μ ν : ℝ) ^ 2 = eN μ ν := by exact_mod_cast e2
                                                                linarith
  have e0R : (eN μ ν : ℝ) ≠ 0 := by exact_mod_cast e0.ne'
  have b2p : (b2 μ ν : ℝ) ≠ 0 := by have : 0 < b2 μ ν := by unfold b2; nlinarith
                                    exact_mod_cast this.ne'
  have hΔ := (delta_pos hp).ne'
  set β1 := algebraMap ℝ A (b1 μ ν); set β2 := algebraMap ℝ A (b2 μ ν); set β3 := algebraMap ℝ A (b3 μ ν); set E := algebraMap ℝ A (eN μ ν)
  have e1A : β1 ^ 2 = β2 ^ 2 - E := by simp only [β1, β2, E]; rw [← map_pow, ← map_pow, ← map_sub, e1R]
  have e2A : β3 ^ 2 = β2 ^ 2 + E := by simp only [β3, β2, E]; rw [← map_pow, ← map_pow, ← map_add, e2R]
  have half : algebraMap ℝ A (1 / 2) * 2 = 1 := by rw [← map_ofNat (algebraMap ℝ A) 2, ← map_mul]; norm_num
  set H := algebraMap ℝ A h
  set D := algebraMap ℝ A d
  rw [map_sub, map_one] at g₁
  constructor
  · rintro ⟨F, hF, hz⟩
    have n := squareB_named (h := h) (d := d) hp h0 h1 h2
    have a1 := hz _ c₁ _ r₂ (n _ _ (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩))
    have a1' := hz _ c₁ _ r₂' (n _ _ (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩))
    have a2 := hz _ c₂ _ r₂ (n _ _ (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩))
    have a3 := hz _ c₃ _ r₃ (n _ _ (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
    have a4 := hz _ c₄ _ r₁ (n _ _ (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))
    have uF : IsUnit (F 2) := L.unit (by rw [show L.π (F 2) = _ from congrFun hF 2]; exact div_ne_zero e0R hΔ)
    rw [g₁] at a1 a1'; rw [g₂] at a2; rw [g₃] at a3; rw [g₄] at a4
    simp only [evA, map_add, map_sub] at a1 a1' a2 a3 a4
    -- g is symmetric about d
    have ug : IsUnit (algebraMap ℝ A (2 * b2 μ ν)) := (isUnit_iff_ne_zero.2 (mul_ne_zero two_ne_zero b2p)).map _
    have s3 : F 3 + 2 * D * F 4 = 0 := ug.mul_left_cancel (by rw [map_mul, map_ofNat]; linear_combination a1 - a1')
    -- f is constant on the direction (1, 2h + r')
    have ur : IsUnit (r' + 2) := L.unit (by rw [map_add, πr, map_ofNat]; positivity)
    have s1 : F 1 + (2 * H + r') * F 2 = 0 := ur.mul_left_cancel (by linear_combination a2 - a1)
    have k3 : F 2 * ((p' + 1) ^ 2 - r' * (p' + 1) - (1 + r')) + F 4 * E = 0 := by
      linear_combination a3 - a1 - (p' + 2) * s1 - (β3 - β2) * s3 - F 4 * e2A
    have k4 : F 2 * ((1 - p') ^ 2 - r' * (1 - p') - (1 + r')) - F 4 * E = 0 := by
      linear_combination a4 - a1 - (2 - p') * s1 - (β1 - β2) * s3 - F 4 * e1A
    have s : 2 * p' ^ 2 - 4 * r' = 0 := uF.mul_left_cancel (by linear_combination k3 + k4)
    linear_combination (-algebraMap ℝ A (1 / 2) * algebraMap ℝ A (1 / 2)) * s - (r' * (1 + 2 * algebraMap ℝ A (1 / 2)) - algebraMap ℝ A (1 / 2) * p' ^ 2) * half
  · intro hr
    have hr2 : 2 * r' = p' ^ 2 := by rw [hr]; linear_combination p' ^ 2 * half
    set l := algebraMap ℝ A (eN μ ν / ((p + 2) * (p ^ 2 / 2 - p))) with hl
    set k : A → A := fun t => t ^ 2 - r' * t with hk
    set i := algebraMap ℝ A (eN μ ν : ℝ)⁻¹ with hi
    have hiE : i * E = 1 := by simp only [hi, E]; rw [← map_mul, inv_mul_cancel₀ e0R, map_one]
    set m := l * (k (1 - p') - k (-1)) * i with hm
    have πl : L.π l = eN μ ν / ((p + 2) * (p ^ 2 / 2 - p)) := by simp [hl]
    have πi : L.π i = (eN μ ν : ℝ)⁻¹ := by simp [hi]
    have πm : L.π m = 1 := by
      rw [hm, hk]; simp only [map_mul, map_sub, map_pow, map_neg, map_one, πl, πi, πp, πr]
      field_simp; ring
    have πH : L.π H = h := by simp [H]
    have πD : L.π D = d := by simp [D]
    have πβ : L.π β2 = b2 μ ν := by simp [β2]
    have mE : m * E = l * (k (1 - p') - k (-1)) := by rw [hm]; linear_combination l * (k (1 - p') - k (-1)) * hiE
    simp only [hk] at mE
    -- l (k(x-h) - k(-1)) + m ((z-d)^2 - b₂^2)
    refine ⟨![l * (H ^ 2 + r' * H - 1 - r') + m * (D ^ 2 - β2 ^ 2), -l * (2 * H + r'), l, -2 * m * D, m], ?_, fun x hx z hz h0' => ?_⟩
    · funext j
      fin_cases j
      · show L.π (l * (H ^ 2 + r' * H - 1 - r') + m * (D ^ 2 - β2 ^ 2)) = (squareB p h d μ ν).la * (squareB p h d μ ν).c ^ 2 + (squareB p h d μ ν).mu * (squareB p h d μ ν).d ^ 2 - (squareB p h d μ ν).rho
        simp only [map_add, map_mul, map_sub, map_pow, map_one, πm, πl, πH, πD, πβ, πr, squareB]; ring
      · show L.π (-l * (2 * H + r')) = _
        simp only [map_add, map_mul, map_neg, map_ofNat, πl, πH, πr]; simp [squareB, Ell.vec]; ring
      · show L.π l = _
        rw [πl]; simp [squareB, Ell.vec]
      · show L.π (-2 * m * D) = _
        simp only [map_mul, map_neg, map_ofNat, πm, πD]; simp [squareB, Ell.vec]
      · show L.π m = _
        rw [πm]; simp [squareB, Ell.vec]
    · simp only [evA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rcases named x hx z hz h0' with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
      · rw [g₁]; simp only [map_add]; ring
      · rw [g₁]; simp only [map_sub]; ring
      · rw [g₂]; simp only [map_add]; ring
      · rw [g₂]; simp only [map_sub]; ring
      · rw [g₃]; simp only [map_add]; linear_combination m * e2A + mE + l * (p' ^ 2 - 2 * r') * 0 - 2 * l * hr2
      · rw [g₃]; simp only [map_sub]; linear_combination m * e2A + mE - 2 * l * hr2
      · rw [g₄]; simp only [map_add]; linear_combination m * e1A - mE
      · rw [g₄]; simp only [map_sub]; linear_combination m * e1A - mE

/-! ## Parts (b) and (c) with the caps -/

/-- w is a chord cap for the pairs {a, b}, {c, e} of columns, in one of the possible orders, and it has only its named rim cells -/
def CapOf (cols rows : Set ℝ) (w : Ell) (a b c e : ℝ) : Prop :=
  ∃ x₁ x₂ x₃ x₄ d B : ℝ, w = chordB x₁ x₂ x₄ d B ∧ x₁ < x₃ ∧ x₃ < x₄ ∧ x₁ + x₂ = x₃ + x₄ ∧ 1 < B ∧ x₁ ∈ cols ∧ x₂ ∈ cols ∧ x₃ ∈ cols ∧ x₄ ∈ cols ∧ d + 1 ∈ rows ∧ d + B ∈ rows ∧
    (∀ x ∈ cols, ∀ z ∈ rows, (chordB x₁ x₂ x₄ d B).F x z = 0 → ((x = x₁ ∨ x = x₂) ∧ (z = d + 1 ∨ z = d - 1)) ∨ ((x = x₃ ∨ x = x₄) ∧ (z = d + B ∨ z = d - B))) ∧
    ((((x₁ = a ∧ x₂ = b) ∨ (x₁ = b ∧ x₂ = a)) ∧ ((x₃ = c ∧ x₄ = e) ∨ (x₃ = e ∧ x₄ = c))) ∨ (((x₁ = c ∧ x₂ = e) ∨ (x₁ = e ∧ x₂ = c)) ∧ ((x₃ = a ∧ x₄ = b) ∨ (x₃ = b ∧ x₄ = a))))

/-- part (a) for the pairs {a, b}, {c, e} in any order -/
theorem capOf_lift (L : Loc A) {cols rows : Set ℝ} {α : ℝ → A × A} {w : Ell} {a b c e : ℝ} (h : CapOf cols rows w a b c e) (R : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = e → ResP L α x) (l : Lifts L cols rows α w) : Mult (α b - α a) (α e - α c) := by
  obtain ⟨x₁, x₂, x₃, x₄, d, B, rfl, h13, h34, hs, hB, c₁, c₂, c₃, c₄, r₁, r₂, nm, o⟩ := h
  have R' : ResP L α x₁ ∧ ResP L α x₂ ∧ ResP L α x₃ ∧ ResP L α x₄ := by
    rcases o with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ⟨R _ (by simp), R _ (by simp), R _ (by simp), R _ (by simp)⟩
  obtain ⟨e₁, e₂, e₃, e₄⟩ := R'
  have m := (chord_lift L h13 h34 hs hB c₁ c₂ c₃ c₄ r₁ r₂ e₁ e₂ e₃ e₄ nm).1 l
  have u : ∀ {x y : ℝ}, ResP L α x → ResP L α y → x ≠ y → IsUnit (α x - α y).1 := fun hx hy n => pi_ne (by rw [hx.1, hy.1]; exact n)
  have n12 : x₁ ≠ x₂ := by intro q; linarith
  rw [mult_iff (u e₂ e₁ n12.symm) (u e₄ e₃ h34.ne')] at m
  simp only [Prod.fst_sub, Prod.snd_sub] at m
  rcases o with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [mult_iff (u e₂ e₁ n12.symm) (u e₄ e₃ h34.ne')]; simp only [Prod.fst_sub, Prod.snd_sub]; linear_combination m
  · rw [mult_iff (u e₂ e₁ n12.symm) (u e₃ e₄ h34.ne)]; simp only [Prod.fst_sub, Prod.snd_sub]; linear_combination -m
  · rw [mult_iff (u e₁ e₂ n12) (u e₄ e₃ h34.ne')]; simp only [Prod.fst_sub, Prod.snd_sub]; linear_combination -m
  · rw [mult_iff (u e₁ e₂ n12) (u e₃ e₄ h34.ne)]; simp only [Prod.fst_sub, Prod.snd_sub]; linear_combination m
  · rw [mult_iff (u e₄ e₃ h34.ne') (u e₂ e₁ n12.symm)]; simp only [Prod.fst_sub, Prod.snd_sub]; linear_combination -m
  · rw [mult_iff (u e₃ e₄ h34.ne) (u e₂ e₁ n12.symm)]; simp only [Prod.fst_sub, Prod.snd_sub]; linear_combination m
  · rw [mult_iff (u e₄ e₃ h34.ne') (u e₁ e₂ n12)]; simp only [Prod.fst_sub, Prod.snd_sub]; linear_combination m
  · rw [mult_iff (u e₃ e₄ h34.ne) (u e₁ e₂ n12)]; simp only [Prod.fst_sub, Prod.snd_sub]; linear_combination -m

/-- LEMMA (b), with the caps. Printed words: "If s is not an integer, and the caps for {j-1,s+1},{j,s} can be lifted for three integers j<s, then there is s' ∈ A such that s and s+1 are good with the values s' and s'+1."
HAND PROOF. By part (a) the caps give the hypothesis of `new_mult`. FIDELITY. `CapOf` says that the cap has only its named rim cells and belongs to these two pairs of columns. That s is no integer is not used. -/
theorem new_good (L : Loc A) {cols rows : Set ℝ} {α : ℝ → A × A} {s : ℝ} (j : Fin 3 → ℤ) (hj : Function.Injective j) (hs : ∀ k, (j k : ℝ) < s) (w : Fin 3 → Ell)
    (int : ∀ k, Good α (j k) (algebraMap ℝ A (j k)) ∧ Good α ((j k : ℝ) - 1) (algebraMap ℝ A (j k - 1))) (e : ResP L α s) (e' : ResP L α (s + 1))
    (cp : ∀ k, CapOf cols rows (w k) ((j k : ℝ) - 1) (s + 1) (j k) s) (l : ∀ k, Lifts L cols rows α (w k)) : ∃ s' : A, Good α s s' ∧ Good α (s + 1) (s' + 1) := by
  refine new_mult L j hj hs int e e' fun k => capOf_lift L (cp k) (fun x hx => ?_) (l k)
  rcases hx with rfl | rfl | rfl | rfl
  · have g := (int k).2; unfold Good at g; unfold ResP; rw [g]; constructor <;> simp
  · exact e'
  · have g := (int k).1; unfold Good at g; unfold ResP; rw [g]; constructor <;> simp
  · exact e

/-- LEMMA (c), with the caps: x is good with the value y₁' + y₂' - y' if this number is z₁' + z₂' - z', and the caps for {x,y},{y₁,y₂} and {x,z},{z₁,z₂} can be lifted.
HAND PROOF. By part (a) the caps give the hypotheses of `sum_mult`. FIDELITY. See `sum_mult`. -/
theorem sum_good (L : Loc A) {cols rows : Set ℝ} {α : ℝ → A × A} {w w' : Ell} {x y y₁ y₂ z z₁ z₂ : ℝ} {y' y₁' y₂' z' z₁' z₂' : A} (hyz : y ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hy : y₁ ≠ y₂) (hz : z₁ ≠ z₂)
    (ex : ResP L α x) (ey : ResP L α y) (ey₁ : ResP L α y₁) (ey₂ : ResP L α y₂) (ez : ResP L α z) (ez₁ : ResP L α z₁) (ez₂ : ResP L α z₂)
    (gy : Good α y y') (gy₁ : Good α y₁ y₁') (gy₂ : Good α y₂ y₂') (gz : Good α z z') (gz₁ : Good α z₁ z₁') (gz₂ : Good α z₂ z₂')
    (cp : CapOf cols rows w y x y₁ y₂) (cp' : CapOf cols rows w' z x z₁ z₂) (l : Lifts L cols rows α w) (l' : Lifts L cols rows α w') (e : y₁' + y₂' - y' = z₁' + z₂' - z') : Good α x (y₁' + y₂' - y') :=
  sum_mult L hyz hxy hxz hy hz ex ey ey₁ ey₂ ez ez₁ ez₂ gy gy₁ gy₂ gz gz₁ gz₂ (capOf_lift L cp (by rintro u (rfl | rfl | rfl | rfl) <;> assumption) l) (capOf_lift L cp' (by rintro u (rfl | rfl | rfl | rfl) <;> assumption) l') e

end

end PT4.LocSys
