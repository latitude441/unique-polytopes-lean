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
THE INTEGER POINTS OVER A. Points a'_k (k = 0..N), b'_k (k = 0..M) over A with residues (k, k^2), and caps over A of the types D, X, D', X' and the three level caps L1, L2, L3: then a'_k = p + k u + k^2 w over A with p, u, w of residue (0,0), (1,0), (0,1), and the same for b'_k.
HAND PROOF. That of `Library/NumberFields/IntegerPoints.lean` with units of A in place of numbers that are not 0.
(i) In a cap f, g of the table one entry of the linear part of f is a unit, and the same for g: otherwise the residue of f is constant; the residue of the cap has three rim cells in three different rows, no three points (k, k^2) are on a line, so the residue of the cap is 0, against the hypothesis (`ncf`, `ncg`).
So two chords in level lines of f have determinant 0 (`parA`).
(ii) `one_numberA`: e_(k-1) + e_(k+1) = κ e_k with one κ in A: the determinant of two neighbouring chords has residue 2, so it is a unit; the residue of κ is 2. Hence κ, κ + 1, κ + 2 are units.
(iii) `levelsA`: if f(a'_(c-2)) = f(a'_(c+2)) and y = f(a'_(c+1)) - f(a'_c), then y is a unit, f(a'_(c+2)) - f(a'_c) = (κ+2) y, f(a'_(c+4)) - f(a'_c) = κ^2 (κ+2) y. The caps L1, L2 give (κ+2) z y (κ-2)(κ+1) = 0 with units κ+2, z, y, κ+1, so κ = 2.
(iv) `parabolaA`: κ = 2 gives the parabola by the recursion; 2 is a unit. (v) L3 gives 15 x (μ - 2) = 0 with the unit 15 x, so μ = 2.
FIDELITY. X, Y : ℤ → A are the coordinates of the points a'_k, X', Y' those of b'_k; `RP` says that their residues are (k, k^2) for the k in the range. `CapA` is `Cap` of `Library/NumberFields/IntegerPoints.lean` with equations over A, for a cap whose residue is not 0. The rims are the lists rimD .. rimL3 of `Library/NumberFields/IntegerPoints.lean`, cell for cell.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
Let N, M >= 16, let points a_0, .., a_N and b_0, .., b_M over A have the residues (k, k^2), and let caps over A of the seven given types exist at the places that the statement names. Then a_k = p + k u + k^2 w for vectors p, u, w over A with the residues (0,0), (1,0), (0,1), and the same holds for the b_k (`integer_pointsA`).
-/

/-! # Local structure: integer points

An extract: this file holds only the declarations that the theorems of this repository use. -/

open PT4.Red.Int
namespace PT4.LocSch

section

variable {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A)
/-- value of the affine function (u, v, w) at the point (x, y) of A × A -/
def afA (f : A × A × A) (x y : A) : A := f.1 + f.2.1 * x + f.2.2 * y

/-- the points (X k, Y k), 0 ≤ k ≤ N, have residue (k, k^2) -/
def RP (X Y : ℤ → A) (N : ℤ) : Prop := ∀ k : ℤ, 0 ≤ k → k ≤ N → L.π (X k) = k ∧ L.π (Y k) = (k : ℝ) ^ 2

/-- a cap over A with a residue that is not 0, whose rim contains the cells of R -/
def CapA (X Y X' Y' : ℤ → A) (R : List (ℤ × ℤ)) : Prop :=
  ∃ f g : A × A × A, (∀ p ∈ R, afA f (X p.1) (Y p.1) + afA g (X' p.2) (Y' p.2) = 0) ∧
    ¬ (L.π f.2.1 = 0 ∧ L.π f.2.2 = 0 ∧ L.π g.2.1 = 0 ∧ L.π g.2.2 = 0 ∧ L.π (f.1 + g.1) = 0)

/-- the points (X k, Y k) are p + k u + k^2 w -/
def ParA (X Y : ℤ → A) (px py ux uy wx wy : A) (k : ℤ) : Prop :=
  X k = px + (k : A) * ux + (k : A) ^ 2 * wx ∧ Y k = py + (k : A) * uy + (k : A) ^ 2 * wy

variable {L}
/-- an affine function with one value at three points (k, k^2) is constant -/
theorem nc3 {i j k : ℤ} (dij : i ≠ j) (djk : j ≠ k) (dik : i ≠ k) {v w : ℝ} (e1 : v * i + w * (i : ℝ) ^ 2 = v * j + w * (j : ℝ) ^ 2) (e2 : v * j + w * (j : ℝ) ^ 2 = v * k + w * (k : ℝ) ^ 2) : v = 0 ∧ w = 0 := by
  have a : (i : ℝ) - j ≠ 0 := sub_ne_zero.2 (by exact_mod_cast dij)
  have b : (j : ℝ) - k ≠ 0 := sub_ne_zero.2 (by exact_mod_cast djk)
  have c : (i : ℝ) - k ≠ 0 := sub_ne_zero.2 (by exact_mod_cast dik)
  have h1 : v + w * (i + j) = 0 := (mul_eq_zero.1 (show ((i : ℝ) - j) * _ = 0 by linear_combination e1)).resolve_left a
  have h2 : v + w * (j + k) = 0 := (mul_eq_zero.1 (show ((j : ℝ) - k) * _ = 0 by linear_combination e2)).resolve_left b
  have hw : w = 0 := (mul_eq_zero.1 (show ((i : ℝ) - k) * w = 0 by linear_combination h1 - h2)).resolve_left c
  exact ⟨by rw [hw] at h1; linarith, hw⟩

theorem parA {v w u1 u2 s1 s2 : A} (h1 : v * u1 + w * u2 = 0) (h2 : v * s1 + w * s2 = 0) (h : IsUnit v ∨ IsUnit w) : u1 * s2 - u2 * s1 = 0 := by
  rcases h with h | h
  · exact h.mul_right_eq_zero.1 (by linear_combination s2 * h1 - u2 * h2)
  · exact h.mul_right_eq_zero.1 (by linear_combination -s1 * h1 + u1 * h2)

/-- not both residues 0: one is a unit -/
theorem un2 {v w : A} (h : ¬ (L.π v = 0 ∧ L.π w = 0)) : IsUnit v ∨ IsUnit w := by
  rcases not_and_or.1 h with k | k
  · exact .inl (L.unit k)
  · exact .inr (L.unit k)

section capsA

variable {X Y X' Y' : ℤ → A} {N M : ℤ}
/-- the linear part of f has a unit, if the rim has cells in three different rows -/
theorem ncf (hb : RP L X' Y' M) {f g : A × A × A} (hne : ¬ (L.π f.2.1 = 0 ∧ L.π f.2.2 = 0 ∧ L.π g.2.1 = 0 ∧ L.π g.2.2 = 0 ∧ L.π (f.1 + g.1) = 0)) {x1 x2 x3 z1 z2 z3 : ℤ}
    (r1 : afA f (X x1) (Y x1) + afA g (X' z1) (Y' z1) = 0) (r2 : afA f (X x2) (Y x2) + afA g (X' z2) (Y' z2) = 0) (r3 : afA f (X x3) (Y x3) + afA g (X' z3) (Y' z3) = 0)
    (h1 : 0 ≤ z1 ∧ z1 ≤ M) (h2 : 0 ≤ z2 ∧ z2 ≤ M) (h3 : 0 ≤ z3 ∧ z3 ≤ M) (d12 : z1 ≠ z2) (d23 : z2 ≠ z3) (d13 : z1 ≠ z3) : IsUnit f.2.1 ∨ IsUnit f.2.2 := by
  refine un2 (L := L) ?_
  rintro ⟨a, b⟩
  have s1 := congrArg L.π r1; have s2 := congrArg L.π r2; have s3 := congrArg L.π r3
  simp only [afA, map_add, map_mul, a, b, zero_mul, add_zero, map_zero, (hb z1 h1.1 h1.2).1, (hb z1 h1.1 h1.2).2, (hb z2 h2.1 h2.2).1, (hb z2 h2.1 h2.2).2, (hb z3 h3.1 h3.2).1, (hb z3 h3.1 h3.2).2] at s1 s2 s3
  obtain ⟨c, d⟩ := nc3 d12 d23 d13 (v := L.π g.2.1) (w := L.π g.2.2) (by linear_combination s1 - s2) (by linear_combination s2 - s3)
  exact hne ⟨a, b, c, d, by rw [c, d] at s1; rw [map_add]; linear_combination s1⟩

/-- the linear part of g has a unit, if the rim has cells in three different columns -/
theorem ncg (ha : RP L X Y N) {f g : A × A × A} (hne : ¬ (L.π f.2.1 = 0 ∧ L.π f.2.2 = 0 ∧ L.π g.2.1 = 0 ∧ L.π g.2.2 = 0 ∧ L.π (f.1 + g.1) = 0)) {x1 x2 x3 z1 z2 z3 : ℤ}
    (r1 : afA f (X x1) (Y x1) + afA g (X' z1) (Y' z1) = 0) (r2 : afA f (X x2) (Y x2) + afA g (X' z2) (Y' z2) = 0) (r3 : afA f (X x3) (Y x3) + afA g (X' z3) (Y' z3) = 0)
    (h1 : 0 ≤ x1 ∧ x1 ≤ N) (h2 : 0 ≤ x2 ∧ x2 ≤ N) (h3 : 0 ≤ x3 ∧ x3 ≤ N) (d12 : x1 ≠ x2) (d23 : x2 ≠ x3) (d13 : x1 ≠ x3) : IsUnit g.2.1 ∨ IsUnit g.2.2 :=
  ncf (X := X') (Y := Y') (X' := X) (Y' := Y) (f := g) (g := f) ha (fun ⟨a, b, c, d, e⟩ => hne ⟨c, d, a, b, by rw [add_comm]; exact e⟩) (by rw [add_comm]; exact r1) (by rw [add_comm]; exact r2) (by rw [add_comm]; exact r3) h1 h2 h3 d12 d23 d13

/-! ## One number -/
theorem one_numberA (ha : RP L X Y N) (hN : 4 ≤ N)
    (hD : ∀ i, 1 ≤ i → i ≤ N - 2 → ∃ v w : A, (IsUnit v ∨ IsUnit w) ∧ v * X i + w * Y i = v * X (i + 1) + w * Y (i + 1) ∧ v * X (i - 1) + w * Y (i - 1) = v * X (i + 2) + w * Y (i + 2))
    (hX : ∀ i, 2 ≤ i → i ≤ N - 2 → ∃ v w : A, (IsUnit v ∨ IsUnit w) ∧ v * X (i - 1) + w * Y (i - 1) = v * X (i + 1) + w * Y (i + 1) ∧ v * X (i - 2) + w * Y (i - 2) = v * X (i + 2) + w * Y (i + 2)) :
    ∃ κ : A, L.π κ = 2 ∧ ∀ k, 1 ≤ k → k ≤ N - 2 →
      X k - X (k - 1) + (X (k + 2) - X (k + 1)) = κ * (X (k + 1) - X k) ∧ Y k - Y (k - 1) + (Y (k + 2) - Y (k + 1)) = κ * (Y (k + 1) - Y k) := by
  let Cr : ℤ → A := fun k => (X k - X (k - 1)) * (Y (k + 1) - Y k) - (Y k - Y (k - 1)) * (X (k + 1) - X k)
  have hC : ∀ k, 1 ≤ k → k + 1 ≤ N → IsUnit (Cr k) := by
    intro k h1 h2
    apply L.unit
    simp only [Cr, map_sub, map_mul, (ha k (by omega) (by omega)).1, (ha k (by omega) (by omega)).2, (ha (k - 1) (by omega) (by omega)).1, (ha (k - 1) (by omega) (by omega)).2, (ha (k + 1) (by omega) (by omega)).1, (ha (k + 1) (by omega) (by omega)).2]
    push_cast
    intro e
    have : (2 : ℝ) = 0 := by linear_combination e
    norm_num at this
  let Kn : ℤ → A := fun k => ((X k - X (k - 1)) * (Y (k + 2) - Y (k + 1)) - (Y k - Y (k - 1)) * (X (k + 2) - X (k + 1))) * Ring.inverse (Cr k)
  have hKn : ∀ k, 1 ≤ k → k + 1 ≤ N → Kn k * Cr k = (X k - X (k - 1)) * (Y (k + 2) - Y (k + 1)) - (Y k - Y (k - 1)) * (X (k + 2) - X (k + 1)) := fun k h1 h2 => by
    show _ * Ring.inverse (Cr k) * Cr k = _
    rw [mul_assoc, Ring.inverse_mul_cancel _ (hC k h1 h2), mul_one]
  have hK : ∀ k, 1 ≤ k → k ≤ N - 2 → X k - X (k - 1) + (X (k + 2) - X (k + 1)) = Kn k * (X (k + 1) - X k) ∧
      Y k - Y (k - 1) + (Y (k + 2) - Y (k + 1)) = Kn k * (Y (k + 1) - Y k) := by
    intro k h1 h2
    have u := hC k h1 (by omega)
    have q := hKn k h1 (by omega)
    obtain ⟨v, w, hvw, e1, e2⟩ := hD k h1 h2
    have key := parA (u1 := X (k + 1) - X k) (u2 := Y (k + 1) - Y k) (s1 := X (k + 2) - X (k - 1)) (s2 := Y (k + 2) - Y (k - 1))
      (by linear_combination -e1) (by linear_combination -e2) hvw
    constructor
    · refine sub_eq_zero.1 (u.mul_left_eq_zero.1 ?_)
      simp only [Cr] at q ⊢
      linear_combination (-(X k - X (k - 1))) * key - (X (k + 1) - X k) * q
    · refine sub_eq_zero.1 (u.mul_left_eq_zero.1 ?_)
      simp only [Cr] at q ⊢
      linear_combination (-(Y k - Y (k - 1))) * key - (Y (k + 1) - Y k) * q
  have step : ∀ k, 2 ≤ k → k ≤ N - 2 → Kn k = Kn (k - 1) := by
    intro k h1 h2
    obtain ⟨v, w, hvw, e1, e2⟩ := hX k h1 h2
    have key := parA (u1 := X (k + 1) - X (k - 1)) (u2 := Y (k + 1) - Y (k - 1)) (s1 := X (k + 2) - X (k - 2)) (s2 := Y (k + 2) - Y (k - 2))
      (by linear_combination -e1) (by linear_combination -e2) hvw
    obtain ⟨rx, ry⟩ := hK k (by omega) h2
    obtain ⟨sx, sy⟩ := hK (k - 1) (by omega) (by omega)
    rw [show k - 1 - 1 = k - 2 by ring, show k - 1 + 2 = k + 1 by ring, show k - 1 + 1 = k by ring] at sx sy
    refine sub_eq_zero.1 ((hC k (by omega) (by omega)).mul_left_eq_zero.1 ?_)
    simp only [Cr]
    linear_combination key - (X (k + 1) - X (k - 1)) * (ry + sy) + (Y (k + 1) - Y (k - 1)) * (rx + sx)
  have all : ∀ m : ℕ, (m : ℤ) + 1 ≤ N - 2 → Kn ((m : ℤ) + 1) = Kn 1 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      push_cast at hm ⊢
      have e := step ((m : ℤ) + 2) (by omega) (by omega)
      rw [show (m : ℤ) + 2 - 1 = (m : ℤ) + 1 by ring] at e
      rw [show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring, e]
      exact ih (by omega)
  refine ⟨Kn 1, ?_, fun k h1 h2 => ?_⟩
  · have e := congrArg L.π (hK 1 le_rfl (by omega)).1
    simp only [map_sub, map_mul, map_add, (ha 1 (by omega) (by omega)).1, (ha (1 - 1) (by omega) (by omega)).1, (ha (1 + 1) (by omega) (by omega)).1, (ha (1 + 2) (by omega) (by omega)).1] at e
    push_cast at e
    linear_combination -e
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    rw [← all m h2]
    exact hK _ h1 h2

/-! ## Levels -/
theorem levelsA (ha : RP L X Y N) {κ : A} (hκ : L.π κ = 2)
    (rec : ∀ k, 1 ≤ k → k ≤ N - 2 → X k - X (k - 1) + (X (k + 2) - X (k + 1)) = κ * (X (k + 1) - X k) ∧ Y k - Y (k - 1) + (Y (k + 2) - Y (k + 1)) = κ * (Y (k + 1) - Y k))
    {c : ℤ} (hc1 : 2 ≤ c) (hc2 : c ≤ N - 4) {v w : A} (hvw : IsUnit v ∨ IsUnit w) (hl : v * X (c - 2) + w * Y (c - 2) = v * X (c + 2) + w * Y (c + 2)) :
    IsUnit ((v * X (c + 1) + w * Y (c + 1)) - (v * X c + w * Y c)) ∧
    (v * X (c + 2) + w * Y (c + 2)) - (v * X c + w * Y c) = (κ + 2) * ((v * X (c + 1) + w * Y (c + 1)) - (v * X c + w * Y c)) ∧
    (v * X (c + 4) + w * Y (c + 4)) - (v * X c + w * Y c) = κ ^ 2 * (κ + 2) * ((v * X (c + 1) + w * Y (c + 1)) - (v * X c + w * Y c)) := by
  have S : ∀ k, 1 ≤ k → k ≤ N - 2 → (v * X k + w * Y k) - (v * X (k - 1) + w * Y (k - 1)) +
      ((v * X (k + 2) + w * Y (k + 2)) - (v * X (k + 1) + w * Y (k + 1))) = κ * ((v * X (k + 1) + w * Y (k + 1)) - (v * X k + w * Y k)) := by
    intro k h1 h2
    obtain ⟨r1, r2⟩ := rec k h1 h2
    linear_combination v * r1 + w * r2
  have sm := S (c - 1) (by omega) (by omega)
  have s0 := S c (by omega) (by omega)
  have s1 := S (c + 1) (by omega) (by omega)
  have s2 := S (c + 2) (by omega) (by omega)
  rw [show c - 1 - 1 = c - 2 by ring, show c - 1 + 2 = c + 1 by ring, show c - 1 + 1 = c by ring] at sm
  rw [show c + 1 - 1 = c by ring, show c + 1 + 2 = c + 3 by ring, show c + 1 + 1 = c + 2 by ring] at s1
  rw [show c + 2 - 1 = c + 1 by ring, show c + 2 + 2 = c + 4 by ring, show c + 2 + 1 = c + 3 by ring] at s2
  have uκ : IsUnit κ := L.unit (by rw [hκ]; norm_num)
  have e1 : v * X (c + 1) + w * Y (c + 1) - (v * X (c - 1) + w * Y (c - 1)) = 0 := uκ.mul_right_eq_zero.1 (by linear_combination -sm - s0 - hl)
  refine ⟨L.unit fun y0 => ?_, by linear_combination s0 - e1, by linear_combination s2 + (1 + κ) * s1 + κ * (1 + κ) * (s0 - e1)⟩
  have f1 := congrArg L.π e1
  simp only [map_sub, map_add, map_mul, map_zero, (ha c (by omega) (by omega)).1, (ha c (by omega) (by omega)).2, (ha (c - 1) (by omega) (by omega)).1, (ha (c - 1) (by omega) (by omega)).2,
    (ha (c + 1) (by omega) (by omega)).1, (ha (c + 1) (by omega) (by omega)).2] at f1 y0
  obtain ⟨a, b⟩ := nc3 (i := c - 1) (j := c) (k := c + 1) (by omega) (by omega) (by omega) (v := L.π v) (w := L.π w) (by linear_combination y0 - f1) (by linear_combination -y0)
  have z : (0 : ℝ) ≠ 0 := by
    rcases hvw with k | k
    · have := (k.map L.π).ne_zero; rw [a] at this; exact this
    · have := (k.map L.π).ne_zero; rw [b] at this; exact this
  exact z rfl

/-! ## The parabola -/
theorem parabolaA (ha : RP L X Y N) (hN : 4 ≤ N)
    (rec : ∀ k, 1 ≤ k → k ≤ N - 2 → X k - X (k - 1) + (X (k + 2) - X (k + 1)) = 2 * (X (k + 1) - X k) ∧ Y k - Y (k - 1) + (Y (k + 2) - Y (k + 1)) = 2 * (Y (k + 1) - Y k)) :
    ∃ px py ux uy wx wy : A, (L.π px = 0 ∧ L.π py = 0 ∧ L.π ux = 1 ∧ L.π uy = 0 ∧ L.π wx = 0 ∧ L.π wy = 1) ∧ ∀ k : ℤ, 0 ≤ k → k ≤ N → ParA X Y px py ux uy wx wy k := by
  obtain ⟨h, hh⟩ : ∃ h : A, 2 * h = 1 := ⟨algebraMap ℝ A (1 / 2), by rw [← map_ofNat (algebraMap ℝ A) 2, ← map_mul]; norm_num⟩
  have πh : L.π h = 1 / 2 := by have := congrArg L.π hh; rw [map_mul, map_ofNat, map_one] at this; linarith
  have x0 := ha 0 le_rfl (by omega); have x1 := ha 1 (by omega) (by omega); have x2 := ha 2 (by omega) (by omega)
  push_cast at x0 x1 x2
  refine ⟨X 0, Y 0, X 1 - X 0 - h * (X 2 - 2 * X 1 + X 0), Y 1 - Y 0 - h * (Y 2 - 2 * Y 1 + Y 0), h * (X 2 - 2 * X 1 + X 0), h * (Y 2 - 2 * Y 1 + Y 0), ?_, ?_⟩
  · simp only [map_sub, map_add, map_mul, map_ofNat, x0.1, x0.2, x1.1, x1.2, x2.1, x2.2, πh]
    norm_num
  generalize hpx : X 0 = px; generalize hpy : Y 0 = py
  generalize hux : X 1 - px - h * (X 2 - 2 * X 1 + px) = ux; generalize huy : Y 1 - py - h * (Y 2 - 2 * Y 1 + py) = uy
  generalize hwx : h * (X 2 - 2 * X 1 + px) = wx; generalize hwy : h * (Y 2 - 2 * Y 1 + py) = wy
  have h0 : ParA X Y px py ux uy wx wy 0 := by simp [ParA, hpx, hpy]
  have h1 : ParA X Y px py ux uy wx wy 1 := by
    simp only [ParA]; push_cast; constructor
    · linear_combination hux + hwx
    · linear_combination huy + hwy
  have h2 : ParA X Y px py ux uy wx wy 2 := by
    simp only [ParA]; push_cast; constructor
    · linear_combination 2 * hux + 4 * hwx - (X 2 - 2 * X 1 + px) * hh
    · linear_combination 2 * huy + 4 * hwy - (Y 2 - 2 * Y 1 + py) * hh
  have base : ∀ m : ℕ, (m : ℤ) + 2 ≤ N → ParA X Y px py ux uy wx wy m ∧ ParA X Y px py ux uy wx wy ((m : ℤ) + 1) ∧ ParA X Y px py ux uy wx wy ((m : ℤ) + 2) := by
    intro m
    induction m with
    | zero => intro _; norm_num; exact ⟨h0, h1, h2⟩
    | succ m ih =>
      intro hm
      obtain ⟨p0, p1, p2⟩ := ih (by omega)
      obtain ⟨r1, r2⟩ := rec ((m : ℤ) + 1) (by omega) (by omega)
      rw [show (m : ℤ) + 1 - 1 = m by ring, show (m : ℤ) + 1 + 2 = m + 3 by ring, show (m : ℤ) + 1 + 1 = m + 2 by ring] at r1 r2
      have p3 : ParA X Y px py ux uy wx wy ((m : ℤ) + 3) := by
        simp only [ParA] at p0 p1 p2 ⊢
        push_cast at p0 p1 p2 ⊢
        constructor
        · linear_combination r1 + 3 * p2.1 - 3 * p1.1 + p0.1
        · linear_combination r2 + 3 * p2.2 - 3 * p1.2 + p0.2
      have q1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      have q2 : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by push_cast; ring
      have q3 : ((m + 1 : ℕ) : ℤ) + 2 = (m : ℤ) + 3 := by push_cast; ring
      rw [q2, q3, q1]
      exact ⟨p1, p2, p3⟩
  intro k hk0 hkN
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
  by_cases hm : (m : ℤ) + 2 ≤ N
  · exact (base m hm).1
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = N - 2 := ⟨(N - 2).toNat, by omega⟩
    have b := base q (by omega)
    rcases (show (m : ℤ) = q + 1 ∨ (m : ℤ) = q + 2 by omega) with e | e
    · rw [e]; exact b.2.1
    · rw [e]; exact b.2.2

/-! ## What the caps give -/
theorem capDA (hb : RP L X' Y' M) {i j : ℤ} (hj1 : 1 ≤ j) (hj2 : j ≤ M - 1) (hc : CapA L X Y X' Y' (rimD i j)) :
    ∃ v w : A, (IsUnit v ∨ IsUnit w) ∧ v * X i + w * Y i = v * X (i + 1) + w * Y (i + 1) ∧ v * X (i - 1) + w * Y (i - 1) = v * X (i + 2) + w * Y (i + 2) := by
  obtain ⟨f, g, hr, hne⟩ := hc
  have r1 := hr (i, j + 1) (by simp [rimD])
  have r2 := hr (i + 1, j + 1) (by simp [rimD])
  have r3 := hr (i, j - 1) (by simp [rimD])
  have r5 := hr (i - 1, j) (by simp [rimD])
  have r6 := hr (i + 2, j) (by simp [rimD])
  refine ⟨f.2.1, f.2.2, ncf hb hne r1 r3 r5 (by constructor <;> omega) (by constructor <;> omega) (by constructor <;> omega) (by omega) (by omega) (by omega), ?_, ?_⟩ <;> simp only [afA] at r1 r2 r5 r6
  · linear_combination r1 - r2
  · linear_combination r5 - r6

theorem capXA (hb : RP L X' Y' M) {i j : ℤ} (hj1 : 1 ≤ j) (hj2 : j ≤ M - 1) (hc : CapA L X Y X' Y' (rimX i j)) :
    ∃ v w : A, (IsUnit v ∨ IsUnit w) ∧ v * X (i - 1) + w * Y (i - 1) = v * X (i + 1) + w * Y (i + 1) ∧ v * X (i - 2) + w * Y (i - 2) = v * X (i + 2) + w * Y (i + 2) := by
  obtain ⟨f, g, hr, hne⟩ := hc
  have r1 := hr (i - 1, j + 1) (by simp [rimX])
  have r2 := hr (i + 1, j + 1) (by simp [rimX])
  have r3 := hr (i - 1, j - 1) (by simp [rimX])
  have r5 := hr (i - 2, j) (by simp [rimX])
  have r6 := hr (i + 2, j) (by simp [rimX])
  refine ⟨f.2.1, f.2.2, ncf hb hne r1 r3 r5 (by constructor <;> omega) (by constructor <;> omega) (by constructor <;> omega) (by omega) (by omega) (by omega), ?_, ?_⟩ <;> simp only [afA] at r1 r2 r5 r6
  · linear_combination r1 - r2
  · linear_combination r5 - r6

/-- the same cap with the two factors exchanged -/
theorem CapA.swap {R : List (ℤ × ℤ)} (h : CapA L X Y X' Y' R) : CapA L X' Y' X Y (R.map Prod.swap) := by
  obtain ⟨f, g, hr, hne⟩ := h
  refine ⟨g, f, fun p hp => ?_, fun ⟨a, b, c, d, e⟩ => hne ⟨c, d, a, b, by rw [add_comm]; exact e⟩⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  rw [add_comm]; exact hr q hq

theorem CapA.sub {R R' : List (ℤ × ℤ)} (h : CapA L X Y X' Y' R) (s : ∀ p ∈ R', p ∈ R) : CapA L X Y X' Y' R' := by
  obtain ⟨f, g, hr, hne⟩ := h
  exact ⟨f, g, fun p hp => hr p (s p hp), hne⟩

theorem capDA' (ha : RP L X Y N) {i j : ℤ} (hi1 : 1 ≤ i) (hi2 : i ≤ N - 1) (hc : CapA L X Y X' Y' (rimD' i j)) :
    ∃ v w : A, (IsUnit v ∨ IsUnit w) ∧ v * X' j + w * Y' j = v * X' (j + 1) + w * Y' (j + 1) ∧ v * X' (j - 1) + w * Y' (j - 1) = v * X' (j + 2) + w * Y' (j + 2) :=
  capDA ha hi1 hi2 (hc.swap.sub fun p hp => by simp only [rimD, rimD', List.map, Prod.swap, List.mem_cons, List.mem_nil_iff, or_false] at hp ⊢; tauto)

theorem capXA' (ha : RP L X Y N) {i j : ℤ} (hi1 : 1 ≤ i) (hi2 : i ≤ N - 1) (hc : CapA L X Y X' Y' (rimX' i j)) :
    ∃ v w : A, (IsUnit v ∨ IsUnit w) ∧ v * X' (j - 1) + w * Y' (j - 1) = v * X' (j + 1) + w * Y' (j + 1) ∧ v * X' (j - 2) + w * Y' (j - 2) = v * X' (j + 2) + w * Y' (j + 2) :=
  capXA ha hi1 hi2 (hc.swap.sub fun p hp => by simp only [rimX, rimX', List.map, Prod.swap, List.mem_cons, List.mem_nil_iff, or_false] at hp ⊢; tauto)

/-! ## The theorem -/
theorem integer_pointsA (hN : 16 ≤ N) (hM : 16 ≤ M) (ha : RP L X Y N) (hb : RP L X' Y' M)
    (hD : ∀ i, 1 ≤ i → i ≤ N - 2 → ∃ j, 1 ≤ j ∧ j ≤ M - 1 ∧ CapA L X Y X' Y' (rimD i j))
    (hX : ∀ i, 2 ≤ i → i ≤ N - 2 → ∃ j, 1 ≤ j ∧ j ≤ M - 1 ∧ CapA L X Y X' Y' (rimX i j))
    (hD' : ∀ j, 1 ≤ j → j ≤ M - 2 → ∃ i, 1 ≤ i ∧ i ≤ N - 1 ∧ CapA L X Y X' Y' (rimD' i j))
    (hX' : ∀ j, 2 ≤ j → j ≤ M - 2 → ∃ i, 1 ≤ i ∧ i ≤ N - 1 ∧ CapA L X Y X' Y' (rimX' i j))
    {c d c' c1 c1' : ℤ} (hc : 2 ≤ c ∧ c ≤ N - 4) (hd : 4 ≤ d ∧ d ≤ N - 4) (hc' : 8 ≤ c' ∧ c' ≤ M - 8)
    (hc1 : 8 ≤ c1 ∧ c1 ≤ N - 8) (hc1' : 2 ≤ c1' ∧ c1' ≤ M - 4)
    (L1 : CapA L X Y X' Y' (rimL1 c c')) (L2 : CapA L X Y X' Y' (rimL2 d c')) (L3 : CapA L X Y X' Y' (rimL3 c1 c1')) :
    (∃ px py ux uy wx wy : A, (L.π px = 0 ∧ L.π py = 0 ∧ L.π ux = 1 ∧ L.π uy = 0 ∧ L.π wx = 0 ∧ L.π wy = 1) ∧ ∀ k : ℤ, 0 ≤ k → k ≤ N → ParA X Y px py ux uy wx wy k) ∧
    (∃ px py ux uy wx wy : A, (L.π px = 0 ∧ L.π py = 0 ∧ L.π ux = 1 ∧ L.π uy = 0 ∧ L.π wx = 0 ∧ L.π wy = 1) ∧ ∀ k : ℤ, 0 ≤ k → k ≤ M → ParA X' Y' px py ux uy wx wy k) := by
  obtain ⟨κ, k0, recA⟩ := one_numberA ha (by omega)
    (fun i h1 h2 => by obtain ⟨j, j1, j2, cp⟩ := hD i h1 h2; exact capDA hb j1 j2 cp)
    (fun i h1 h2 => by obtain ⟨j, j1, j2, cp⟩ := hX i h1 h2; exact capXA hb j1 j2 cp)
  obtain ⟨μ, m0, recB⟩ := one_numberA hb (by omega)
    (fun j h1 h2 => by obtain ⟨i, i1, i2, cp⟩ := hD' j h1 h2; exact capDA' ha i1 i2 cp)
    (fun j h1 h2 => by obtain ⟨i, i1, i2, cp⟩ := hX' j h1 h2; exact capXA' ha i1 i2 cp)
  -- the caps L1 and L2 with the same rows: κ = 2
  have hκ : κ = 2 := by
    obtain ⟨f, g, r, ne⟩ := L1
    obtain ⟨f', g', r', ne'⟩ := L2
    have a1 := r (c, c' + 8) (by simp [rimL1])
    have a2 := r (c + 1, c' + 7) (by simp [rimL1])
    have a3 := r (c + 2, c' + 2) (by simp [rimL1])
    have a4 := r (c - 2, c' + 2) (by simp [rimL1])
    have a5 := r (c + 2, c' - 2) (by simp [rimL1])
    have b1 := r' (d, c' + 8) (by simp [rimL2])
    have b2 := r' (d + 2, c' + 7) (by simp [rimL2])
    have b3 := r' (d - 2, c' + 7) (by simp [rimL2])
    have b4 := r' (d + 4, c' + 2) (by simp [rimL2])
    have b5 := r' (d + 4, c' - 2) (by simp [rimL2])
    have fne := ncf hb ne a1 a2 a3 (by constructor <;> omega) (by constructor <;> omega) (by constructor <;> omega) (by omega) (by omega) (by omega)
    have fne' := ncf hb ne' b1 b2 b4 (by constructor <;> omega) (by constructor <;> omega) (by constructor <;> omega) (by omega) (by omega) (by omega)
    simp only [afA] at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
    obtain ⟨y0, y2, -⟩ := levelsA ha k0 recA hc.1 hc.2 fne (by linear_combination a4 - a3)
    obtain ⟨z0, z2, z4⟩ := levelsA ha k0 recA (c := d) (by omega) hd.2 fne' (by linear_combination b3 - b2)
    have lg : (X' (c' + 2) - X' (c' - 2)) * g.2.1 + (Y' (c' + 2) - Y' (c' - 2)) * g.2.2 = 0 := by linear_combination a3 - a5
    have lg' : (X' (c' + 2) - X' (c' - 2)) * g'.2.1 + (Y' (c' + 2) - Y' (c' - 2)) * g'.2.2 = 0 := by linear_combination b4 - b5
    have Δu : IsUnit (X' (c' + 2) - X' (c' - 2)) := L.unit (by
      rw [map_sub, (hb _ (by omega) (by omega)).1, (hb _ (by omega) (by omega)).1]; push_cast
      intro e; have : (4 : ℝ) = 0 := by linear_combination e
      norm_num at this)
    have pg := parA lg lg' (.inl Δu)
    have cr : (g'.2.1 * (X' (c' + 2) - X' (c' + 8)) + g'.2.2 * (Y' (c' + 2) - Y' (c' + 8))) *
        (g.2.1 * (X' (c' + 7) - X' (c' + 8)) + g.2.2 * (Y' (c' + 7) - Y' (c' + 8))) =
        (g'.2.1 * (X' (c' + 7) - X' (c' + 8)) + g'.2.2 * (Y' (c' + 7) - Y' (c' + 8))) *
        (g.2.1 * (X' (c' + 2) - X' (c' + 8)) + g.2.2 * (Y' (c' + 2) - Y' (c' + 8))) := by
      linear_combination (-((X' (c' + 2) - X' (c' + 8)) * (Y' (c' + 7) - Y' (c' + 8)) - (Y' (c' + 2) - Y' (c' + 8)) * (X' (c' + 7) - X' (c' + 8)))) * pg
    have eG2 : g.2.1 * (X' (c' + 2) - X' (c' + 8)) + g.2.2 * (Y' (c' + 2) - Y' (c' + 8)) =
        -((κ + 2) * ((f.2.1 * X (c + 1) + f.2.2 * Y (c + 1)) - (f.2.1 * X c + f.2.2 * Y c))) := by linear_combination a3 - a1 - y2
    have eG7 : g.2.1 * (X' (c' + 7) - X' (c' + 8)) + g.2.2 * (Y' (c' + 7) - Y' (c' + 8)) =
        -((f.2.1 * X (c + 1) + f.2.2 * Y (c + 1)) - (f.2.1 * X c + f.2.2 * Y c)) := by linear_combination a2 - a1
    have eH2 : g'.2.1 * (X' (c' + 2) - X' (c' + 8)) + g'.2.2 * (Y' (c' + 2) - Y' (c' + 8)) =
        -(κ ^ 2 * (κ + 2) * ((f'.2.1 * X (d + 1) + f'.2.2 * Y (d + 1)) - (f'.2.1 * X d + f'.2.2 * Y d))) := by linear_combination b4 - b1 - z4
    have eH7 : g'.2.1 * (X' (c' + 7) - X' (c' + 8)) + g'.2.2 * (Y' (c' + 7) - Y' (c' + 8)) =
        -((κ + 2) * ((f'.2.1 * X (d + 1) + f'.2.2 * Y (d + 1)) - (f'.2.1 * X d + f'.2.2 * Y d))) := by linear_combination b2 - b1 - z2
    rw [eG2, eG7, eH2, eH7] at cr
    have key : (κ + 2) * (((f'.2.1 * X (d + 1) + f'.2.2 * Y (d + 1)) - (f'.2.1 * X d + f'.2.2 * Y d)) *
        ((f.2.1 * X (c + 1) + f.2.2 * Y (c + 1)) - (f.2.1 * X c + f.2.2 * Y c))) * ((κ - 2) * (κ + 1)) = 0 := by
      linear_combination cr
    have k2 : IsUnit (κ + 2) := L.unit (by rw [map_add, k0, map_ofNat]; norm_num)
    have k1 : IsUnit (κ + 1) := L.unit (by rw [map_add, k0, map_one]; norm_num)
    exact sub_eq_zero.1 (k1.mul_left_eq_zero.1 ((k2.mul (z0.mul y0)).mul_right_eq_zero.1 key))
  obtain ⟨px, py, ux, uy, wx, wy, hres, hpar⟩ := parabolaA ha (by omega) (fun k h1 h2 => by
    have := recA k h1 h2; rw [hκ] at this; exact this)
  -- the cap L3: μ = 2
  have hμ : μ = 2 := by
    obtain ⟨f, g, r, ne⟩ := L3
    have a1 := r (c1 + 8, c1') (by simp [rimL3])
    have a2 := r (c1 + 7, c1' + 1) (by simp [rimL3])
    have a3 := r (c1 + 2, c1' + 2) (by simp [rimL3])
    have a4 := r (c1 - 2, c1' + 2) (by simp [rimL3])
    have a5 := r (c1 + 2, c1' - 2) (by simp [rimL3])
    have gne := ncg ha ne a1 a2 a3 (by constructor <;> omega) (by constructor <;> omega) (by constructor <;> omega) (by omega) (by omega) (by omega)
    simp only [afA] at a1 a2 a3 a4 a5
    obtain ⟨yB0, yB2, -⟩ := levelsA hb m0 recB hc1'.1 hc1'.2 gne (by linear_combination a5 - a3)
    have p8 := hpar (c1 + 8) (by omega) (by omega)
    have p7 := hpar (c1 + 7) (by omega) (by omega)
    have p2 := hpar (c1 + 2) (by omega) (by omega)
    have pm := hpar (c1 - 2) (by omega) (by omega)
    simp only [ParA] at p8 p7 p2 pm
    push_cast at p8 p7 p2 pm
    have hb0 : (f.2.1 * ux + f.2.2 * uy) + 2 * (c1 : A) * (f.2.1 * wx + f.2.2 * wy) = 0 := by
      have u4 : IsUnit (4 : A) := L.unit (by rw [map_ofNat]; norm_num)
      apply u4.mul_right_eq_zero.1
      linear_combination a3 - a4 + f.2.1 * pm.1 - f.2.1 * p2.1 + f.2.2 * pm.2 - f.2.2 * p2.2
    have e60 : g.2.1 * (X' (c1' + 2) - X' c1') + g.2.2 * (Y' (c1' + 2) - Y' c1') = 60 * (f.2.1 * wx + f.2.2 * wy) := by
      linear_combination (a3 - a1) - f.2.1 * (p2.1 - p8.1) - f.2.2 * (p2.2 - p8.2) + 6 * hb0
    have e15 : g.2.1 * (X' (c1' + 1) - X' c1') + g.2.2 * (Y' (c1' + 1) - Y' c1') = 15 * (f.2.1 * wx + f.2.2 * wy) := by
      linear_combination (a2 - a1) - f.2.1 * (p7.1 - p8.1) - f.2.2 * (p7.2 - p8.2) + hb0
    have h1 : IsUnit (15 * (f.2.1 * wx + f.2.2 * wy)) := by
      rw [← e15]
      convert yB0 using 1; ring
    have h2 : 15 * (f.2.1 * wx + f.2.2 * wy) * (μ - 2) = 0 := by
      linear_combination -yB2 + e60 - (μ + 2) * e15
    exact sub_eq_zero.1 (h1.mul_right_eq_zero.1 h2)
  exact ⟨⟨px, py, ux, uy, wx, wy, hres, hpar⟩, parabolaA hb (by omega) (fun k h1 h2 => by
    have := recB k h1 h2; rw [hμ] at this; exact this)⟩

end capsA

end

end PT4.LocSch
