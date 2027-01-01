/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.Layout
public import Library.NumberFields.Exist
public import Library.NumberFields.Unique

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The weak form SysW of an arithmetic system, in which holes of caps may overlap.
Definitions only.

Notes on the statements. SysW differs from PT4.Arith.ArithSys as follows. (I2) (disjoint holes) and (I2hole) are left out; in place of them no two caps are proportional (`prop`). In (I3) and (I4) only the VALID rim cells count: cells with F_i = 0 at which no cap of the system is negative. `rim` here is the set of the VALID zero cells of a cap. The polytope is `PT4.Arith.pol`, the same formula as before. `Layout` and `Exist` are the structures for this rim (Exist without the statement on coordinates in a subfield, which is not needed). `FaceProj G w e`: the vertices w (e i) are the vertices of a face of w, each listed once, and an injective linear map carries (1, G i) to a positive multiple of (1, w (e i)) for each i, that is, a projective map that is defined on the polygon carries G to this face, vertex by vertex. Since it is injective, the face has the dimension of G.

=== STATEMENTS
* SysW, rim, Inc, HasRim, Layout : Definitions. FaceProj G w e, for points G i of the plane (i in a set I), points w x of R^4 (x in a set J) and a map e from I to J: e is injective; the points w (e i), i in I, are exactly the vertices of w on one face (there is an affine function that is >= 0 on all w x and 0 exactly at the x in the image of e); there is an injective linear map phi of R x R^2 into R x R^4 with phi(1, G i) = c_i (1, w (e i)), c_i > 0, for each i. SysW N1 M1 X C (weak arithmetic system): X is a finite set of numbers between 0 and N1, no one an integer; C is a family of ellipses la (x-c)^2 + mu (z-d)^2 - rho with la, mu, rho > 0, each positive for x >= N1 and for z >= M1; no two of them are proportional; a cell (x,z), x in {0,..,N1} + X, z in {0,..,M1}, is valid if no cap of C is negative there; (I3) each cap is known from its valid zero cells up to a factor; (I4) if pairwise different points a(x) of the plane, with a(k) = (k,k^2) for integers k, and affine functions f_i, g_i satisfy f_i(a(x)) + g_i((z,z^2)) = 0 at the valid zero cells of C_i and > 0 at the other valid cells, then a(x) = (x,x^2) for x in X. Holes of different caps may overlap. rim: the set of the valid zero cells of a cap, among all caps of the completion theorem. Inc: the vertices that belong to a valid cell.
-/

/-! # Faces: defs

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.Face

open PT4.Arith

/-! ## 2. Systems with overlapping holes -/
/-- arithmetic system in the weak sense: holes of different caps may overlap, only valid rim cells count -/
structure SysW {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → Ell) : Prop where
  hX : ∀ x ∈ X, 0 < x ∧ x < N1 ∧ ∀ k : ℤ, x ≠ k
  ell : ∀ i, 0 < (C i).la ∧ 0 < (C i).mu
  I1 : ∀ i, ∀ x z : ℝ, (N1 : ℝ) ≤ x ∨ (M1 : ℝ) ≤ z → 0 < (C i).F x z
  prop : ∀ i j, ∀ k : ℝ, (C j).vec = k • (C i).vec → i = j
  I3 : ∀ i, ∀ e : Fin 5 → ℝ, (∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C i).F x z = 0 → (∀ j, 0 ≤ (C j).F x z) →
      e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = 0) →
    ∃ k : ℝ, ∀ x z : ℝ, e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = k * (C i).F x z
  I4 : ∀ a : ℝ → ℝ × ℝ, (∀ k : ℕ, k ≤ N1 → a k = pt k) → Set.InjOn a (Cols N1 X) →
    (∀ i, ∃ f g : Fin 3 → ℝ, (∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C i).F x z = 0 → (∀ j, 0 ≤ (C j).F x z) → aff f (a x) + aff g (pt z) = 0) ∧
      ∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (∀ j, 0 ≤ (C j).F x z) → 0 < (C i).F x z → 0 < aff f (a x) + aff g (pt z)) →
    ∀ x ∈ X, a x = pt x

section

variable {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → Ell)

/-- the cell (t,r) is a VALID rim cell of c -/
def rim (c : Kap ι N1 M1 X) (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) : Prop := val N1 M1 X C c t r = 0 ∧ ok N1 M1 X C t r

/-- the vertices on the facet of the cell (t,r) -/
def Inc (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) : Vtx ι N1 M1 X → Prop
  | .inl i => t = i ∨ t = i + 1
  | .inr (.inl j) => r = j ∨ r = j + 1
  | .inr (.inr c) => rim N1 M1 X C c t r

/-- some cap of C0 is zero at the integer cells of the list R -/
def HasRim (R : List (ℤ × ℤ)) : Prop := ∃ d : {c : Ix0 // c.Ok N1 M1 X.card}, ∀ p ∈ R, (cap0 N1 M1 X d.1).F (p.1 : ℝ) (p.2 : ℝ) = 0

open PT4.Red PT4.Red.Int in
/-- What the uniqueness half may use. -/
structure Layout : Prop where
  mono : ∀ t t', t < t' → t' < nn N1 X → col N1 X t < col N1 X t'
  mem : ∀ t, t < nn N1 X → col N1 X t ∈ Cols (N1 + 100) X
  surj : ∀ x ∈ Cols (N1 + 100) X, ∃ t, t < nn N1 X ∧ col N1 X t = x
  /-- each zero cell of a cap of C0 is valid -/
  rim0 : ∀ (d : {c : Ix0 // c.Ok N1 M1 X.card}) t r, val N1 M1 X C (.inr d) t r = 0 → ok N1 M1 X C t r
  off : ∀ c, ∃ t r, ok N1 M1 X C t r ∧ ¬ rim N1 M1 X C c t r
  row : ∀ r a b, ∃ t, ok N1 M1 X C t r ∧ t ≠ a ∧ t ≠ b
  colu : ∀ t a b, ∃ r, ok N1 M1 X C t r ∧ r ≠ a ∧ r ≠ b
  dom : ∃ j₀ : ZMod (mm M1), ∀ j, j ≠ j₀ → j ≠ j₀ + 1 → j ≠ j₀ + 2 → Three (ok N1 M1 X C) (rim N1 M1 X C) j
  dom' : ∃ i₀ : ZMod (nn N1 X), ∀ i, i ≠ i₀ → i ≠ i₀ + 1 → i ≠ i₀ + 2 → Three (fun r t => ok N1 M1 X C t r) (fun c r t => rim N1 M1 X C c t r) i
  conn : Conn (ok N1 M1 X C)
  /-- each cap is known from its valid rim cells, up to a factor -/
  ker : ∀ c, ∀ e : Fin 5 → ℝ, (∀ t r, rim N1 M1 X C c t r → TT N1 M1 X t r e = 0) → ∃ k : ℝ, e = k • (cap N1 M1 X C c).vec
  ok1 : ∀ t r, col N1 X t.val ∈ Cols N1 X → r.val ≤ M1 → (∀ i, 0 ≤ (C i).F (col N1 X t.val) (r.val : ℝ)) → ok N1 M1 X C t r
  capD : ∀ i : ℤ, 1 ≤ i → i ≤ (N1 + 100 : ℤ) - 2 → ∃ j : ℤ, 1 ≤ j ∧ j ≤ (M1 + 100 : ℤ) - 1 ∧ HasRim N1 M1 X (rimD i j)
  capX : ∀ i : ℤ, 2 ≤ i → i ≤ (N1 + 100 : ℤ) - 2 → ∃ j : ℤ, 1 ≤ j ∧ j ≤ (M1 + 100 : ℤ) - 1 ∧ HasRim N1 M1 X (rimX i j)
  capD' : ∀ j : ℤ, 1 ≤ j → j ≤ (M1 + 100 : ℤ) - 2 → ∃ i : ℤ, 1 ≤ i ∧ i ≤ (N1 + 100 : ℤ) - 1 ∧ HasRim N1 M1 X (rimD' i j)
  capX' : ∀ j : ℤ, 2 ≤ j → j ≤ (M1 + 100 : ℤ) - 2 → ∃ i : ℤ, 1 ≤ i ∧ i ≤ (N1 + 100 : ℤ) - 1 ∧ HasRim N1 M1 X (rimX' i j)
  capL1 : HasRim N1 M1 X (rimL1 (N1 + 40) (M1 + 45))
  capL2 : HasRim N1 M1 X (rimL2 (N1 + 48) (M1 + 45))
  capL3 : HasRim N1 M1 X (rimL3 (N1 + 47) (M1 + 56))

end

end PT4.Face
