/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.DimSix.Main
public import Library.NumberFields.Reduct
public import Library.NumberFields.IntegerPoints

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

This file holds the definitions for the completion theorem (Theorem 10.2 of the paper on projectively unique polytopes) and one formula. The arithmetic systems are those of Definition 10.1 there, up to the differences below.

Arithmetic systems. For a real number t let pt(t) = (t, t^2). An ellipse is given by F(x,z) = la (x-c)^2 + mu (z-d)^2 - rho; its coefficient vector for (1, x, x^2, z, z^2) is vec. Its hole consists of the cells with F < 0 and its rim of the cells with F = 0. An arithmetic system (ArithSys) has natural numbers N1, M1, a finite set X of real numbers x with 0 < x < N1 that are not integers, and ellipses C_i with la, mu, rho > 0. The columns are Cols(N1) = X and the integers 0, ..., N1, and the rows are 0, ..., M1. The conditions are:
(I1) C_i(x,z) > 0 for real x, z with x >= N1 or z >= M1.
(I2hole) Each C_i has a cell with a negative value. (I2) At a cell of the hole of C_i each other C_j is positive.
(I3) A function e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2 that is 0 at all rim cells of C_i is a multiple of C_i.
(I4) Let a be a map from R to R^2 with a(k) = (k, k^2) for the integers k from 0 to N1, injective on the columns. Suppose that for each i there are affine functions f, g on R^2 such that f(a(x)) + g(pt(z)) is 0 at all rim cells (x,z) of C_i, and positive at all cells where all C_j are >= 0 and C_i is positive. Then a(x) = (x, x^2) for all x in X.
The differences from the printed definition are in (I4) and in the labels of the caps. In (I4) the columns are those up to N1 only, the points need only be different, and the sign condition is at all open cells outside the rim. The index set of the caps is any type; finiteness is asked where it is needed.

The caps that complete the system. The full list of columns has the integers 0, ..., N1+100 and X, in increasing order (col), so there are nn = N1 + |X| + 101 columns, and mm = M1 + 101 rows. The numbers of the columns and rows are residues modulo nn and mm. The caps C0 (cap0) are the caps D, D', X, X' and the domino caps for columns with neighbours at any distance, at the places of the row and column services, and three level caps: 15 (x-N1-40)^2 + (z-M1-45)^2 - 64, 15 (x-N1-48)^2 + 4 (z-M1-45)^2 - 256 and (x-N1-47)^2 + 15 (z-M1-56)^2 - 64.
The polytope. A cell is valid (ok) if no cap is negative there. The form of the cell (t,r) on R^5 is TT(e) = e_0 + e_1 p + e_2 p^2 + e_3 r + e_4 r^2 with p = col(t). The vertices as vectors are the sides of the two polygons, that is, the coefficients of (x-p)(x-p') for neighbouring columns p, p' and of -(x - last)(x - first) for the pair (last, first), the same for the rows, and the vectors of the caps. hgt is the sum of the forms of all valid cells, and pol is the point (e_1, e_2, e_3, e_4)/hgt(e) of R^4. Inc(t,r) is the set of the vertices on the cell: the two sides at the column t, the two sides at the row r and the caps with (t,r) in the rim.
Layout and Exist are lists of properties that other files prove. Layout has all the combinatorial facts about the caps for the uniqueness; Exist says that pol is a polytope, that valid cells give faces, that hgt is positive on the vertices, and that pol has coordinates in each subfield of R that contains X.

T_vec. The form of the point (pt(x), pt(z)) at vec(w) is la c^2 + mu d^2 - rho - 2 la c x + la x^2 - 2 mu d z + mu z^2 = la (x-c)^2 + mu (z-d)^2 - rho = F(x,z).

=== STATEMENTS
* T_vec : For each ellipse w = (la, mu, rho, c, d) with any real coefficients and all real x, z, the form T of the points (x, x^2) and (z, z^2) has at the coefficient vector of w the value F(x,z) = la (x-c)^2 + mu (z-d)^2 - rho. Here T(p, q)(e) = e_0 + p_1 e_1 + p_2 e_2 + q_1 e_3 + q_2 e_4.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

namespace PT4.Arith

/-! ## 1. Arithmetic systems -/
/-- the point of the parabola with the parameter t -/
def pt (t : ℝ) : ℝ × ℝ := (t, t ^ 2)

/-- an ellipse F(x,z) = la (x-c)^2 + mu (z-d)^2 - rho -/
structure Ell where
  (la mu rho c d : ℝ)

/-- its equation -/
def Ell.F (w : Ell) (x z : ℝ) : ℝ := w.la * (x - w.c) ^ 2 + w.mu * (z - w.d) ^ 2 - w.rho

/-- its vector of coefficients of (1, x, x^2, z, z^2) -/
def Ell.vec (w : Ell) : Fin 5 → ℝ := ![w.la * w.c ^ 2 + w.mu * w.d ^ 2 - w.rho, -2 * w.la * w.c, w.la, -2 * w.mu * w.d, w.mu]

/-- an affine function on the plane -/
def aff (f : Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ := f 0 + f 1 * p.1 + f 2 * p.2

/-- the integers 0, .., N and the extra numbers X -/
def Cols (N : ℕ) (X : Finset ℝ) : Set ℝ := {x | x ∈ X ∨ ∃ k : ℕ, k ≤ N ∧ x = k}

/-- ARITHMETIC SYSTEM: conditions (I1) to (I4), no further rows. The caps are the ellipses C i, the rows are 0, .., M1. The hole of C i: cells with F < 0; the rim: cells with F = 0. -/
structure ArithSys {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → Ell) : Prop where
  hX : ∀ x ∈ X, 0 < x ∧ x < N1 ∧ ∀ k : ℤ, x ≠ k
  ell : ∀ i, 0 < (C i).la ∧ 0 < (C i).mu ∧ 0 < (C i).rho
  I1 : ∀ i, ∀ x z : ℝ, (N1 : ℝ) ≤ x ∨ (M1 : ℝ) ≤ z → 0 < (C i).F x z
  I2hole : ∀ i, ∃ x ∈ Cols N1 X, ∃ z : ℕ, z ≤ M1 ∧ (C i).F x z < 0
  I2 : ∀ i j, i ≠ j → ∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C i).F x z < 0 → 0 < (C j).F x z
  I3 : ∀ i, ∀ e : Fin 5 → ℝ, (∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C i).F x z = 0 → e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = 0) →
    ∃ k : ℝ, ∀ x z : ℝ, e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = k * (C i).F x z
  I4 : ∀ a : ℝ → ℝ × ℝ, (∀ k : ℕ, k ≤ N1 → a k = pt k) → Set.InjOn a (Cols N1 X) →
    (∀ i, ∃ f g : Fin 3 → ℝ, (∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C i).F x z = 0 → aff f (a x) + aff g (pt z) = 0) ∧
      ∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (∀ j, 0 ≤ (C j).F x z) → 0 < (C i).F x z → 0 < aff f (a x) + aff g (pt z)) →
    ∀ x ∈ X, a x = pt x

/-! ## 2. The columns -/
/-- number of columns -/
abbrev nn (N1 : ℕ) (X : Finset ℝ) : ℕ := N1 + X.card + 100 + 1

/-- number of rows -/
abbrev mm (M1 : ℕ) : ℕ := M1 + 100 + 1

/-- the columns 0, .., N1+100 and X -/
noncomputable def colSet (N1 : ℕ) (X : Finset ℝ) : Finset ℝ := X ∪ (Finset.range (N1 + 101)).image (fun k : ℕ => (k : ℝ))

/-- column number t, in the order of the real numbers -/
noncomputable def col (N1 : ℕ) (X : Finset ℝ) (t : ℕ) : ℝ := ((colSet N1 X).sort (· ≤ ·)).getD t 0

/-! ## 3. The caps C0 -/
/-- names of the caps C0: rdom z s = domino cap number s in row z; rD j, rX j = the caps D'(.,j), X'(.,j); cdom t s = domino cap number s in column t; cD i, cX i = the caps D(i,.), X(i,.); three level caps -/
inductive Ix0
  | rdom (z : ℕ) (s : Fin 3)
  | rD (j : ℕ)
  | rX (j : ℕ)
  | cdom (t : ℕ) (s : Fin 3)
  | cD (i : ℕ)
  | cX (i : ℕ)
  | L1
  | L2
  | L3

/-- the ranges of the numbers (k = number of further columns) -/
def Ix0.Ok (N1 M1 k : ℕ) : Ix0 → Prop
  | .rdom z _ => 1 ≤ z ∧ z ≤ M1 + 99
  | .rD j => 1 ≤ j ∧ j ≤ M1 + 98
  | .rX j => 2 ≤ j ∧ j ≤ M1 + 98
  | .cdom t _ => 1 ≤ t ∧ t ≤ N1 + k + 99
  | .cD i => 1 ≤ i ∧ i ≤ N1 + 98
  | .cX i => 2 ≤ i ∧ i ≤ N1 + 98
  | _ => True

/-- first column of the block that serves row z -/
def PR (N1 M1 z : ℕ) : ℕ := if M1 + 57 ≤ z ∧ z ≤ M1 + 97 then N1 + 60 else N1

/-- first row of the block that serves a column with the number (or value) t; e = N1 + k for numbers, e = N1 for values -/
def PC (e M1 t : ℕ) : ℕ := if e ≤ t + 3 ∧ t ≤ e + 37 then M1 + 60 else M1

/-- D(i,j): (x-i)(x-i-1)/2 + (z-j)^2 - 1 -/
noncomputable def eD (i j : ℝ) : Ell := ⟨1 / 2, 1, 9 / 8, i + 1 / 2, j⟩

/-- D'(i,j): (x-i)^2 - 1 + (z-j)(z-j-1)/2 -/
noncomputable def eD' (i j : ℝ) : Ell := ⟨1, 1 / 2, 9 / 8, i, j + 1 / 2⟩

/-- X(i,j): ((x-i)^2 - 1)/3 + (z-j)^2 - 1 -/
noncomputable def eX (i j : ℝ) : Ell := ⟨1 / 3, 1, 4 / 3, i, j⟩

/-- X'(i,j): (x-i)^2 - 1 + ((z-j)^2 - 1)/3 -/
noncomputable def eX' (i j : ℝ) : Ell := ⟨1, 1 / 3, 4 / 3, i, j⟩

/-- domino cap in the column y with the neighbours x < y < x': (t-x)(t-x')/((y-x)(x'-y)) + (z-j)(z-j-1)/2 -/
noncomputable def eC (x y x' j : ℝ) : Ell :=
  ⟨1 / ((y - x) * (x' - y)), 1 / 2, (x' - x) ^ 2 / (4 * ((y - x) * (x' - y))) + 1 / 8, (x + x') / 2, j + 1 / 2⟩

/-- the caps C0 -/
noncomputable def cap0 (N1 M1 : ℕ) (X : Finset ℝ) : Ix0 → Ell
  | .rdom z s => eD ((PR N1 M1 z + 1 + 4 * (s : ℕ) + 2 * (z % 2) : ℕ) : ℝ) z
  | .rD j => eD' ((PR N1 M1 j + 15 + 3 * (j % 3) : ℕ) : ℝ) j
  | .rX j => eX' ((PR N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℝ) j
  | .cdom t s => eC (col N1 X (t - 1)) (col N1 X t) (col N1 X (t + 1)) ((PC (N1 + X.card) M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2) : ℕ) : ℝ)
  | .cD i => eD i ((PC N1 M1 i + 15 + 3 * (i % 3) : ℕ) : ℝ)
  | .cX i => eX i ((PC N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℝ)
  | .L1 => ⟨15, 1, 64, N1 + 40, M1 + 45⟩
  | .L2 => ⟨15, 4, 256, N1 + 48, M1 + 45⟩
  | .L3 => ⟨1, 15, 64, N1 + 47, M1 + 56⟩

section

variable {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → Ell)

/-- names of all caps C0 + C1 -/
abbrev Kap (ι : Type) (N1 M1 : ℕ) (X : Finset ℝ) : Type := ι ⊕ {c : Ix0 // c.Ok N1 M1 X.card}

/-- all caps C1 + C0 -/
noncomputable def cap : Kap ι N1 M1 X → Ell
  | .inl i => C i
  | .inr c => cap0 N1 M1 X c.1

/-- value of the cap c at the cell (t,r) -/
noncomputable def val (c : Kap ι N1 M1 X) (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) : ℝ := (cap N1 M1 X C c).F (col N1 X t.val) (r.val : ℝ)

/-- the cell (t,r) is valid: in no hole -/
def ok (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) : Prop := ∀ c, 0 ≤ val N1 M1 X C c t r

/-- the cell (t,r) is in the rim of c -/
def rim (c : Kap ι N1 M1 X) (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) : Prop := val N1 M1 X C c t r = 0

/-- the form of the cell (t,r) on R^5 -/
noncomputable def TT (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) (e : Fin 5 → ℝ) : ℝ := PT4.Red.T (pt (col N1 X t.val)) (pt (r.val : ℝ)) e

/-- names of the vertices: the sides of A, the sides of B, the caps -/
abbrev Vtx (ι : Type) (N1 M1 : ℕ) (X : Finset ℝ) : Type := ZMod (nn N1 X) ⊕ ZMod (mm M1) ⊕ Kap ι N1 M1 X

/-- the side between the numbers f t and f (t+1) (cyclic, n numbers): coefficients of 1, x, x^2 -/
noncomputable def side (n : ℕ) (f : ℕ → ℝ) (t : ℕ) : Fin 3 → ℝ :=
  if t + 1 < n then ![f t * f (t + 1), -(f t + f (t + 1)), 1] else ![-(f t * f 0), f t + f 0, -1]

/-- the vertices as vectors of R^5 -/
noncomputable def vec : Vtx ι N1 M1 X → Fin 5 → ℝ
  | .inl t => ![side (nn N1 X) (col N1 X) t.val 0, side (nn N1 X) (col N1 X) t.val 1, side (nn N1 X) (col N1 X) t.val 2, 0, 0]
  | .inr (.inl r) => ![side (mm M1) (fun k => (k : ℝ)) r.val 0, 0, 0, side (mm M1) (fun k => (k : ℝ)) r.val 1, side (mm M1) (fun k => (k : ℝ)) r.val 2]
  | .inr (.inr c) => (cap N1 M1 X C c).vec

/-- the sum of the forms of all valid cells -/
noncomputable def hgt (e : Fin 5 → ℝ) : ℝ :=
  open Classical in ∑ t : ZMod (nn N1 X), ∑ r : ZMod (mm M1), if ok N1 M1 X C t r then TT N1 M1 X t r e else 0

/-- THE POLYTOPE: its vertices in R^4 -/
noncomputable def pol (i : Vtx ι N1 M1 X) (j : Fin 4) : ℝ := vec N1 M1 X C i j.succ / hgt N1 M1 X C (vec N1 M1 X C i)

/-- the vertices on the facet of the cell (t,r) -/
def Inc (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) : Vtx ι N1 M1 X → Prop
  | .inl i => t = i ∨ t = i + 1
  | .inr (.inl j) => r = j ∨ r = j + 1
  | .inr (.inr c) => rim N1 M1 X C c t r

/-! ## 5. The two halves -/
/-- some cap has a rim that contains the integer cells of the list R -/
def HasRim (R : List (ℤ × ℤ)) : Prop := ∃ c : Kap ι N1 M1 X, ∀ p ∈ R, (cap N1 M1 X C c).F (p.1 : ℝ) (p.2 : ℝ) = 0

open PT4.Red PT4.Red.Int in
/-- What the uniqueness half may use. -/
structure Layout : Prop where
  mono : ∀ t t', t < t' → t' < nn N1 X → col N1 X t < col N1 X t'
  mem : ∀ t, t < nn N1 X → col N1 X t ∈ Cols (N1 + 100) X
  surj : ∀ x ∈ Cols (N1 + 100) X, ∃ t, t < nn N1 X ∧ col N1 X t = x
  rim_ok : ∀ c t r, rim N1 M1 X C c t r → ok N1 M1 X C t r
  off : ∀ c, ∃ t r, ok N1 M1 X C t r ∧ ¬ rim N1 M1 X C c t r
  row : ∀ r a b, ∃ t, ok N1 M1 X C t r ∧ t ≠ a ∧ t ≠ b
  colu : ∀ t a b, ∃ r, ok N1 M1 X C t r ∧ r ≠ a ∧ r ≠ b
  dom : ∃ j₀ : ZMod (mm M1), ∀ j, j ≠ j₀ → j ≠ j₀ + 1 → j ≠ j₀ + 2 → Three (ok N1 M1 X C) (rim N1 M1 X C) j
  dom' : ∃ i₀ : ZMod (nn N1 X), ∀ i, i ≠ i₀ → i ≠ i₀ + 1 → i ≠ i₀ + 2 → Three (fun r t => ok N1 M1 X C t r) (fun c r t => rim N1 M1 X C c t r) i
  conn : Conn (ok N1 M1 X C)
  /-- each cap is known from its rim, up to a factor -/
  ker : ∀ c, ∀ e : Fin 5 → ℝ, (∀ t r, rim N1 M1 X C c t r → TT N1 M1 X t r e = 0) → ∃ k : ℝ, e = k • (cap N1 M1 X C c).vec
  /-- a cell of the arithmetic system that is in no hole of C1 is valid -/
  ok1 : ∀ t r, col N1 X t.val ∈ Cols N1 X → r.val ≤ M1 → (∀ i, 0 ≤ (C i).F (col N1 X t.val) (r.val : ℝ)) → ok N1 M1 X C t r
  capD : ∀ i : ℤ, 1 ≤ i → i ≤ (N1 + 100 : ℤ) - 2 → ∃ j : ℤ, 1 ≤ j ∧ j ≤ (M1 + 100 : ℤ) - 1 ∧ HasRim N1 M1 X C (rimD i j)
  capX : ∀ i : ℤ, 2 ≤ i → i ≤ (N1 + 100 : ℤ) - 2 → ∃ j : ℤ, 1 ≤ j ∧ j ≤ (M1 + 100 : ℤ) - 1 ∧ HasRim N1 M1 X C (rimX i j)
  capD' : ∀ j : ℤ, 1 ≤ j → j ≤ (M1 + 100 : ℤ) - 2 → ∃ i : ℤ, 1 ≤ i ∧ i ≤ (N1 + 100 : ℤ) - 1 ∧ HasRim N1 M1 X C (rimD' i j)
  capX' : ∀ j : ℤ, 2 ≤ j → j ≤ (M1 + 100 : ℤ) - 2 → ∃ i : ℤ, 1 ≤ i ∧ i ≤ (N1 + 100 : ℤ) - 1 ∧ HasRim N1 M1 X C (rimX' i j)
  capL1 : HasRim N1 M1 X C (rimL1 (N1 + 40) (M1 + 45))
  capL2 : HasRim N1 M1 X C (rimL2 (N1 + 48) (M1 + 45))
  capL3 : HasRim N1 M1 X C (rimL3 (N1 + 47) (M1 + 56))

/-- The existence half: `pol` is a 4-polytope, each valid cell is a face with the vertices of `Inc`, and `pol` has all coordinates in each subfield that contains X. -/
structure Exist : Prop where
  poly : PU6.IsPolytope (pol N1 M1 X C)
  face : ∀ t r, ok N1 M1 X C t r → PU6.IsFace (pol N1 M1 X C) {i | Inc N1 M1 X C t r i}
  /-- the vertices in R^5 and in R^4: a linear form e -> e is positive on the vectors -/
  pos : ∀ i, 0 < hgt N1 M1 X C (vec N1 M1 X C i)
  coord : ∀ L : Subfield ℝ, (∀ x ∈ X, x ∈ L) → ∀ i j, pol N1 M1 X C i j ∈ L

end

/-- the form of a cell at the vector of a cap is the value of the cap -/
theorem T_vec (w : Ell) (x z : ℝ) : PT4.Red.T (pt x) (pt z) w.vec = w.F x z := by
  simp [PT4.Red.T, pt, Ell.vec, Ell.F]; ring

end PT4.Arith
