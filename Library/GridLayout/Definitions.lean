/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Definition 10.1, the conditions (G1) to (G4) of Section 8, and the formulas (11.1) and (11.2) of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

This file contains definitions and two formulas.

Functions and cells. The functions are ev e (x, z) = e0 + e1 x + e2 x^2 + e3 z + e4 z^2. A cap is a function la (x - c)^2 + mu (z - d)^2 - rho with la, mu, rho > 0; it is given by its five numbers. The columns are x_0, ..., x_(n-1), the rows are z_0, ..., z_(m-1), and the cell (t, r) is the point (x_t, z_r). The function vfun is v_t(y) = (y - x_t)(y - x_(t+1)) for t <= n - 2 and v_(n-1)(y) = (y - x_0)(x_(n-1) - y), as in (8.1). A cell is open if no cap of the set C is negative there. The conditions G1, G2, G3, G4 are the printed ones: (G1) holes are not empty and disjoint, and rim cells are open; (G2) three open cells in each row and in each column; (G3) three caps with four rim cells in the rows r - 1, r + 1 (and in the columns t - 1, t + 1); (G4) the graph of the open cells is connected. Rigid w says that each function of the space that is 0 at the rim cells of w is a multiple of w.

The polytope. IsP says that p, with one point for each column, row and cap, is a 4-polytope, that a linear bijection maps the function of each name to a positive multiple of the vector (1, p), and that for each open cell the names whose functions are 0 there form a facet. These are the parts of Lemma 8.1.

Arithmetic systems. System is Definition 10.1: N1, M1 >= 1, the elements of Y are in (0, N1) and are not integers, all elements of C1 are caps, and (A1) to (A4) hold. In (A4) the family alpha is given on all real numbers, but only its values at the columns occur. "Convex polygon in this cyclic order" (ConvexPolygon) says that for each t some affine function is nonnegative at all n points and is 0 exactly at the points with the numbers t and t + 1 modulo n.

chordCap_F. Let c = (x1 + x2)/2, A = (x2 - c)^2 and B = (x4 - c)^2. The chord cap has the numbers la = 1, mu = A - B, rho = B + (A - B) and the centre (c, d). So its value is (x - c)^2 + (A - B)(z - d)^2 - B - (A - B) = (x - c)^2 - B + (A - B)((z - d)^2 - 1), which is (11.1).

squareCap_F. Let r = p^2/2 and la = 48/(p (p^2 - 4)). The square cap has the numbers la, mu = 1, rho = la (r/2 + 1)^2 + 25 and the centre (r/2, d). Its value is la (x - r/2)^2 + (z - d)^2 - rho, which is (11.2).

Par a b c d says that a is not b, c is not d, and the vectors b - a and d - c have the determinant 0, so that the two lines are parallel (or equal).

=== STATEMENTS
* chordCap_F : For all real numbers x1, x2, x4, d, x, z, with c = (x1 + x2)/2: the value of chordCap x1 x2 x4 d at (x, z) is (x - c)^2 - (x4 - c)^2 + ((x2 - c)^2 - (x4 - c)^2) ((z - d)^2 - 1). No order of the numbers is assumed; the number x3 = x1 + x2 - x4 is not an argument.
  Reader verdict: FAITHFUL
* squareCap_F : For all real numbers p, d, x, z, with r = p^2/2 and la = 48/(p (p^2 - 4)): the value of squareCap p d at (x, z) is la (x - r/2)^2 + (z - d)^2 - (la (r/2 + 1)^2 + 25). The condition p > 2 of the paper is not assumed; for p (p^2 - 4) = 0 the quotient la is 0 by the convention for the division by 0.
  Reader verdict: FAITHFUL
-/

namespace PT4.PapLay

open PT4.Arith (Ell pt aff nn mm col)

/-! ## 1. Functions, caps, cells -/

/-- the function e0 + e1 x + e2 x^2 + e3 z + e4 z^2 -/
def ev (e : Fin 5 → ℝ) (x z : ℝ) : ℝ := e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2

/-- a cap: la (x-c)^2 + mu (z-d)^2 - rho with la, mu, rho > 0 -/
def IsCap (w : Ell) : Prop := 0 < w.la ∧ 0 < w.mu ∧ 0 < w.rho

/-- (8.1): v_t = (y - x_t)(y - x_(t+1)) for t <= n-2, and v_(n-1) = (y - x_0)(x_(n-1) - y) -/
def vfun (n : ℕ) (x : ℕ → ℝ) (t : ℕ) (y : ℝ) : ℝ := if t + 1 < n then (y - x t) * (y - x (t + 1)) else (y - x 0) * (x (n - 1) - y)

section model
variable (n m : ℕ) (x z : ℕ → ℝ) (C : Finset Ell)

/-- the cell (t,r) is open: it lies in no hole -/
def Opn (t r : ℕ) : Prop := ∀ w ∈ C, 0 ≤ w.F (x t) (z r)

/-- the cap w is rigid: each function of the space F that is 0 on the rim of w is a multiple of w -/
def Rigid (w : Ell) : Prop :=
  ∀ e : Fin 5 → ℝ, (∀ t < n, ∀ r < m, w.F (x t) (z r) = 0 → ev e (x t) (z r) = 0) → ∃ k : ℝ, ∀ y s : ℝ, ev e y s = k * w.F y s

/-- (G1) -/
def G1 : Prop :=
  (∀ w ∈ C, ∃ t < n, ∃ r < m, w.F (x t) (z r) < 0) ∧
  (∀ w ∈ C, ∀ w' ∈ C, w ≠ w' → ∀ t < n, ∀ r < m, ¬ (w.F (x t) (z r) < 0 ∧ w'.F (x t) (z r) < 0)) ∧
  ∀ w ∈ C, ∀ t < n, ∀ r < m, w.F (x t) (z r) = 0 → Opn x z C t r

/-- (G2) -/
def G2 : Prop :=
  (∀ r < m, ∃ t₁ t₂ t₃, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < n ∧ Opn x z C t₁ r ∧ Opn x z C t₂ r ∧ Opn x z C t₃ r) ∧
  ∀ t < n, ∃ r₁ r₂ r₃, r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < m ∧ Opn x z C t r₁ ∧ Opn x z C t r₂ ∧ Opn x z C t r₃

/-- the numbers i, j are not equal and not neighbours modulo n -/
def Far (n i j : ℕ) : Prop := i ≠ j ∧ (i + 1) % n ≠ j ∧ (j + 1) % n ≠ i

/-- (G3) -/
def G3 : Prop :=
  (∀ r, 1 ≤ r → r + 2 ≤ m → ∃ i : Fin 3 → ℕ, (∀ k, i k + 2 ≤ n) ∧ (∀ k l, k ≠ l → Far n (i k) (i l)) ∧
    ∀ k, ∃ w ∈ C, ∀ t s, (t = i k ∨ t = i k + 1) → (s = r - 1 ∨ s = r + 1) → Opn x z C t s ∧ w.F (x t) (z s) = 0) ∧
  ∀ t, 1 ≤ t → t + 2 ≤ n → ∃ j : Fin 3 → ℕ, (∀ k, j k + 2 ≤ m) ∧ (∀ k l, k ≠ l → Far m (j k) (j l)) ∧
    ∀ k, ∃ w ∈ C, ∀ s r, (s = t - 1 ∨ s = t + 1) → (r = j k ∨ r = j k + 1) → Opn x z C s r ∧ w.F (x s) (z r) = 0

/-- two open cells in one row or in one column -/
def Joined (p q : ℕ × ℕ) : Prop :=
  (p.1 < n ∧ p.2 < m ∧ Opn x z C p.1 p.2) ∧ (q.1 < n ∧ q.2 < m ∧ Opn x z C q.1 q.2) ∧ (p.1 = q.1 ∨ p.2 = q.2)

/-- (G4): the graph of the open cells is connected -/
def G4 : Prop :=
  ∀ p q : ℕ × ℕ, p.1 < n → p.2 < m → Opn x z C p.1 p.2 → q.1 < n → q.2 < m → Opn x z C q.1 q.2 → Relation.ReflTransGen (Joined n m x z C) p q

/-- the names of the vertices of P(C): the columns, the rows, the caps -/
abbrev Name : Type := Fin n ⊕ Fin m ⊕ {w : Ell // w ∈ C}

/-- the function of a name: v_t, u_r or the cap -/
def fun_ : Name n m C → ℝ → ℝ → ℝ
  | .inl t => fun y _ => vfun n x t y
  | .inr (.inl r) => fun _ s => vfun m z r s
  | .inr (.inr w) => w.1.F

/-- Z is the set of the vertices of a facet: a proper face that is in no larger proper face -/
def IsFacet {V : Type} {d : ℕ} (p : V → Fin d → ℝ) (Z : Set V) : Prop :=
  PU6.IsFace p Z ∧ Z ≠ Set.univ ∧ ∀ Z', PU6.IsFace p Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ

/-- P is P(C), with named vertices: `poly` and `bij` are part (a) of Lemma 8.1, `facet` is part (b) -/
structure IsP (p : Name n m C → Fin 4 → ℝ) : Prop where
  poly : PU6.IsPolytope p
  /-- a linear bijection from F to R^5 maps the function of each name to a positive multiple of the vector (1, p) of the vertex -/
  bij : ∃ Θ : (Fin 5 → ℝ) ≃ₗ[ℝ] (ℝ × (Fin 4 → ℝ)), ∀ i, ∃ e : Fin 5 → ℝ, (∀ y s, ev e y s = fun_ n m x z C i y s) ∧ ∃ k : ℝ, 0 < k ∧ Θ e = k • ((1 : ℝ), p i)
  /-- the names with the value 0 at an open cell are the vertices of a facet -/
  facet : ∀ t < n, ∀ r < m, Opn x z C t r → IsFacet p {i | fun_ n m x z C i (x t) (z r) = 0}

end model

/-! ## 2. Convex polygons and the printed condition (A4) -/

/-- p 0, .., p (n-1) are the vertices of a convex polygon in this cyclic order -/
def ConvexPolygon (n : ℕ) (p : ℕ → ℝ × ℝ) : Prop :=
  ∀ t < n, ∃ a b c : ℝ, ∀ s < n, 0 ≤ a + b * (p s).1 + c * (p s).2 ∧ (a + b * (p s).1 + c * (p s).2 = 0 ↔ s = t ∨ s = (t + 1) % n)

/-- there are an affine function f and a polynomial g of degree at most 2 with f(alpha_x) + g(z) = 0 at all rim cells of w and not 0 at some cell -/
def Fits (n m : ℕ) (x z : ℕ → ℝ) (α : ℝ → ℝ × ℝ) (w : Ell) : Prop :=
  ∃ f g : Fin 3 → ℝ, (∀ t < n, ∀ r < m, w.F (x t) (z r) = 0 → aff f (α (x t)) + (g 0 + g 1 * z r + g 2 * z r ^ 2) = 0) ∧
    ∃ t < n, ∃ r < m, aff f (α (x t)) + (g 0 + g 1 * z r + g 2 * z r ^ 2) ≠ 0

/-- the rows 0, 1, 2, .. -/
def row (r : ℕ) : ℝ := r

/-- the PRINTED condition (A4); the columns are the integers 0, .., N1 + 100 and the numbers of Y, the rows are 0, .., M1 + 100 -/
def A4 (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset Ell) : Prop :=
  ∀ α : ℝ → ℝ × ℝ, ConvexPolygon (nn N1 Y) (fun t => α (col N1 Y t)) → (∀ k : ℕ, k ≤ N1 + 100 → α k = ((k : ℝ), (k : ℝ) ^ 2)) →
    (∀ w ∈ C₁, Fits (nn N1 Y) (mm M1) (col N1 Y) row α w) → ∀ y ∈ Y, α y = (y, y ^ 2)

/-- DEFINITION 10.1: arithmetic systems -/
structure System (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset Ell) : Prop where
  hN : 1 ≤ N1
  hM : 1 ≤ M1
  hY : ∀ y ∈ Y, 0 < y ∧ y < N1 ∧ ∀ k : ℤ, y ≠ k
  caps : ∀ w ∈ C₁, IsCap w
  A1 : ∀ w ∈ C₁, ∀ x z : ℝ, (N1 : ℝ) ≤ x ∨ (M1 : ℝ) ≤ z → 0 < w.F x z
  A2hole : ∀ w ∈ C₁, ∃ t < nn N1 Y, ∃ r < mm M1, w.F (col N1 Y t) (row r) < 0
  A2disj : ∀ w ∈ C₁, ∀ w' ∈ C₁, w ≠ w' → ∀ t < nn N1 Y, ∀ r < mm M1, ¬ (w.F (col N1 Y t) (row r) < 0 ∧ w'.F (col N1 Y t) (row r) < 0)
  A2rim : ∀ w ∈ C₁, ∀ w' ∈ C₁, ∀ t < nn N1 Y, ∀ r < mm M1, w.F (col N1 Y t) (row r) = 0 → ¬ w'.F (col N1 Y t) (row r) < 0
  A3 : ∀ w ∈ C₁, Rigid (nn N1 Y) (mm M1) (col N1 Y) row w
  A4 : A4 N1 M1 Y C₁

/-! ## 3. Chord caps and square caps -/

/-- (11.1): the chord cap for {x1, x2}, {x3, x4}, centre row d; c = (x1 + x2)/2 -/
noncomputable def chordCap (x₁ x₂ x₄ d : ℝ) : Ell :=
  ⟨1, (x₂ - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2, (x₄ - (x₁ + x₂) / 2) ^ 2 + ((x₂ - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2), (x₁ + x₂) / 2, d⟩

theorem chordCap_F (x₁ x₂ x₄ d x z : ℝ) : (chordCap x₁ x₂ x₄ d).F x z =
    (x - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2 + ((x₂ - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2) * ((z - d) ^ 2 - 1) := by
  simp only [chordCap, Ell.F]; ring

/-- w is the chord cap for the pairs {p, q} and {r, s} (the order of the two pairs is free), with the centre row d -/
def ChordFor (p q r s d : ℝ) (w : Ell) : Prop :=
  ∃ x₁ x₂ x₃ x₄ : ℝ, x₁ < x₃ ∧ x₃ < x₄ ∧ x₄ < x₂ ∧ x₁ + x₂ = x₃ + x₄ ∧ w = chordCap x₁ x₂ x₄ d ∧
    ((({x₁, x₂} : Set ℝ) = {p, q} ∧ ({x₃, x₄} : Set ℝ) = {r, s}) ∨ (({x₁, x₂} : Set ℝ) = {r, s} ∧ ({x₃, x₄} : Set ℝ) = {p, q}))

/-- (11.2): the square cap for p, with r = p^2/2, la = 48/(p(p^2-4)), rho = la (r/2 + 1)^2 + 25 -/
noncomputable def squareCap (p d : ℝ) : Ell :=
  ⟨48 / (p * (p ^ 2 - 4)), 1, 48 / (p * (p ^ 2 - 4)) * ((p ^ 2 / 2) / 2 + 1) ^ 2 + 25, (p ^ 2 / 2) / 2, d⟩

theorem squareCap_F (p d x z : ℝ) : (squareCap p d).F x z =
    48 / (p * (p ^ 2 - 4)) * (x - (p ^ 2 / 2) / 2) ^ 2 + (z - d) ^ 2 - (48 / (p * (p ^ 2 - 4)) * ((p ^ 2 / 2) / 2 + 1) ^ 2 + 25) := by
  simp only [squareCap, Ell.F]; ring

/-- the line through a, b and the line through c, d are parallel (the points a, b are different, and c, d are different) -/
def Par (a b c d : ℝ × ℝ) : Prop := a ≠ b ∧ c ≠ d ∧ (b.1 - a.1) * (d.2 - c.2) = (b.2 - a.2) * (d.1 - c.1)

end PT4.PapLay

#print axioms PT4.PapLay.chordCap_F
#print axioms PT4.PapLay.squareCap_F
