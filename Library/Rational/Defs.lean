/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DimSix.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Rational.Defs

Definitions for the rational polytopes of `Library.Rational.Main`. Everything is over integer vectors in `Fin 5 → ℤ`: a site `(x,z)` is the vector
`(1, x, x², z, z²)`, a form is the vector of its five coefficients, and a form is evaluated with `⬝ᵥ`.
`m` is the last column and `n` the last row. `O` is the set of centres `(a,b)` of the ordinary forms (doubled coordinates); it has every `a` in
`3..2m-3` and every `b` in `3..2n-3`.

WORDS OF THE PAPER (Section 14). A "form" of these files is a basic or a further function of the paper, and it is a vertex of the polytope. A vector in `pts m n S` is a linear
form in the set `E(K)` of the paper: `site s` is the evaluation at the site `s`, and `Um, Up, Vm, Vp` are the four end forms. `sel m n O` is the set of the basic functions, `ord` is
`w_{a,b}`, `Hf, Kf` are `h_s, k_s`, and `X1, X2, Y1, Y2, Zf` are `w_1, ..., w_5`. `Adm m n O S` is "admissible" for a set `S` of sites that can be smaller than the set `S(K)` of the paper.

CREDIT. The integer grid, the quadratic functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler,
*Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3.
There the points of the grid are the vertices. Here, as in Section 14 of the paper, the functions are the vertices and the points of the grid are linear forms.
-/

open Module

namespace RatPU

abbrev Z5 := Fin 5 → ℤ

/-- the real vector of an integer vector -/
def toR (f : Z5) : Fin 5 → ℝ := fun i => (f i : ℝ)

/-! ### Points -/
def site (s : ℤ × ℤ) : Z5 := ![1, s.1, s.1 ^ 2, s.2, s.2 ^ 2]
def Um : Z5 := ![0, -1, 1, 0, 0]
def Up (m : ℤ) : Z5 := ![0, 1, 2 * m + 1, 0, 0]
def Vm : Z5 := ![0, 0, 0, -1, 1]
def Vp (n : ℤ) : Z5 := ![0, 0, 0, 1, 2 * n + 1]
/-- the vertices of `P(m, n, S)`, not scaled to a section -/
def pts (m n : ℤ) (S : Set (ℤ × ℤ)) : Set Z5 := site '' S ∪ {Um, Up m, Vm, Vp n}

/-! ### Forms -/
def ht : Z5 := ![1, 0, 0, 0, 0]
def Hf (s : ℤ) : Z5 := ![s * (s + 1), -(2 * s + 1), 1, 0, 0]
def Kf (s : ℤ) : Z5 := ![s * (s + 1), 0, 0, -(2 * s + 1), 1]
/-- `A(2x-a)² + B(2z-b)² - L` -/
def mixed (a b A B L : ℤ) : Z5 := ![A * a ^ 2 + B * b ^ 2 - L, -(4 * A * a), 4 * A, -(4 * B * b), 4 * B]
def rr (t : ℤ) : ℤ := 2 - t % 2
def dl (t : ℤ) : ℤ := (rr t + 2) ^ 2 - rr t ^ 2
/-- the ordinary form with centre `(a,b)` -/
def ord (c : ℤ × ℤ) : Z5 := mixed c.1 c.2 (dl c.2) (dl c.1) (dl c.2 * rr c.1 ^ 2 + dl c.1 * rr c.2 ^ 2 + dl c.2 * dl c.1)
def X1 : Z5 := mixed 1 (-1) 5 1 126
def X2 (m : ℤ) : Z5 := mixed (2 * m - 2) (-1) 5 4 504
def Y1 : Z5 := mixed (-1) 17 1 5 126
def Y2 (n : ℤ) : Z5 := mixed (-1) (2 * n - 2) 4 5 504
def Zf (m n : ℤ) : Z5 := mixed (2 * m + 1) (2 * n + 1) 1 1 130
/-- the five special forms -/
def spec (m n : ℤ) : Set Z5 := {X1, X2 m, Y1, Y2 n, Zf m n}
/-- the selected forms, that is, the basic functions of the paper: `m + n + 10 + |O|` of them -/
def sel (m n : ℤ) (O : Finset (ℤ × ℤ)) : Set Z5 :=
  {ht} ∪ Hf '' Set.Icc (-1) m ∪ Kf '' Set.Icc (-1) n ∪ ord '' (O : Set (ℤ × ℤ)) ∪ spec m n

/-- at least three of the four sites `(2x, 2z) = (a ± u, b ± v)` are in `S`: all but at most the one with signs `(σ, τ)` -/
def Three (S : Set (ℤ × ℤ)) (a b u v : ℤ) : Prop :=
  ∃ σ τ : ℤ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧ ∀ σ' τ' : ℤ, (σ' = 1 ∨ σ' = -1) → (τ' = 1 ∨ τ' = -1) → (σ', τ') ≠ (σ, τ) →
    ((a + σ' * u) / 2, (b + τ' * v) / 2) ∈ S

/-- the twenty required sites of the table of special forms -/
def req (m n : ℤ) : List (ℤ × ℤ) :=
  [(0, 5), (1, 5), (2, 4), (3, 0),  (m, 5), (m - 2, 5), (m - 4, 4), (m - 6, 0),
   (5, 8), (5, 9), (4, 10), (0, 11),  (5, n), (5, n - 2), (4, n - 4), (0, n - 6),
   (m - 1, n - 5), (m - 3, n - 4), (m - 4, n - 3), (m - 5, n - 1)]

/-- `S` is admissible for `m`, `n` and the centres `O` -/
structure Adm (m n : ℤ) (O : Finset (ℤ × ℤ)) (S : Set (ℤ × ℤ)) : Prop where
  hm : 11 ≤ m
  hn : 11 ≤ n
  box : ∀ s ∈ S, 0 ≤ s.1 ∧ s.1 ≤ m ∧ 0 ≤ s.2 ∧ s.2 ≤ n
  col : ∀ x, 0 ≤ x → x ≤ m → ∃ z, (x, z) ∈ S
  row : ∀ z, 0 ≤ z → z ≤ n → ∃ x, (x, z) ∈ S
  cen : ∀ c ∈ O, 3 ≤ c.1 ∧ c.1 ≤ 2 * m - 3 ∧ 3 ≤ c.2 ∧ c.2 ≤ 2 * n - 3
  cenA : ∀ a, 3 ≤ a → a ≤ 2 * m - 3 → ∃ b, (a, b) ∈ O
  cenB : ∀ b, 3 ≤ b → b ≤ 2 * n - 3 → ∃ a, (a, b) ∈ O
  rect1 : ∀ c ∈ O, Three S c.1 c.2 (rr c.1) (rr c.2 + 2)
  rect2 : ∀ c ∈ O, Three S c.1 c.2 (rr c.1 + 2) (rr c.2)
  sp : ∀ s ∈ req m n, s ∈ S
  nnO : ∀ c ∈ O, ∀ s ∈ S, 0 ≤ ord c ⬝ᵥ site s
  nnS : ∀ f ∈ spec m n, ∀ s ∈ S, 0 ≤ f ⬝ᵥ site s

/-- the strong form of rigidity: zeros and signs of the forms `F` alone fix the labelled vectors `X`, up to a linear map and positive
factors -/
def Rigid (X F : Set Z5) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V], finrank ℝ V = 5 → ∀ (x' : X → V) (f' : F → Dual ℝ V),
    (∀ f x, 0 ≤ f' f (x' x) ∧ (f' f (x' x) = 0 ↔ f.1 ⬝ᵥ x.1 = 0)) →
    ∃ (g : (Fin 5 → ℝ) ≃ₗ[ℝ] V) (k : X → ℝ), ∀ x, 0 < k x ∧ x' x = k x • g (toR x.1)

/-- what the dual side needs of the list `H` of facet forms: it holds the selected forms `F`, each form is nonnegative on `X`, its zeros in
`X` have rank four, and no two forms are proportional -/
structure DualData (X F : Set Z5) (H : Finset Z5) : Prop where
  sub : ∀ f ∈ F, f ∈ H
  nonneg : ∀ h ∈ H, ∀ x ∈ X, 0 ≤ h ⬝ᵥ x
  pos : ∀ h ∈ H, ∃ x ∈ X, 0 < h ⬝ᵥ x
  rank : ∀ h ∈ H, ∀ y : Fin 5 → ℝ, (∀ x ∈ X, h ⬝ᵥ x = 0 → y ⬝ᵥ toR x = 0) → ∃ c : ℝ, y = c • toR h
  indep : ∀ h ∈ H, ∀ h' ∈ H, ∀ c : ℝ, toR h' = c • toR h → h' = h
  span : Submodule.span ℝ (toR '' (H : Set Z5)) = ⊤

/-- the data for the vertex number `v` -/
def Has (v : ℕ) : Prop := ∃ (m n : ℤ) (O : Finset (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (H : Finset Z5),
  Adm m n O S ∧ DualData (pts m n S) (sel m n O) H ∧ H.card = v

/-- the conclusion of both targets -/
def Good (d v : ℕ) : Prop :=
  ∃ p : Fin v → Fin d → ℝ, (∀ i k, ∃ q : ℚ, p i k = (q : ℝ)) ∧ PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p

/-! ### Checks of the definitions on the printed values -/
example : (sel 25 25 ∅).Nonempty := ⟨ht, by simp [sel]⟩
example : ord (3, 39) ⬝ᵥ site (1, 18) = 0 ∧ ord (3, 39) ⬝ᵥ site (0, 19) = 0 ∧ 0 < ord (3, 39) ⬝ᵥ site (4, 18) := by decide
example : ∀ s ∈ (req 40 40).take 4, X1 ⬝ᵥ site s = 0 := by decide
example : ∀ s ∈ ((req 40 40).drop 4).take 4, X2 40 ⬝ᵥ site s = 0 := by decide
example : ∀ s ∈ ((req 40 40).drop 8).take 4, Y1 ⬝ᵥ site s = 0 := by decide
example : ∀ s ∈ ((req 40 40).drop 12).take 4, Y2 40 ⬝ᵥ site s = 0 := by decide
example : ∀ s ∈ (req 40 40).drop 16, Zf 40 40 ⬝ᵥ site s = 0 := by decide

end RatPU
