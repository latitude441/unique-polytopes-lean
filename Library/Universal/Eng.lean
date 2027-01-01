/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Universal.Down
public import Library.Classes.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE ENGINE. From a family of weak systems that depend on a point y of ANY set Y (finite or infinite), with one sign pattern for all y and with caps that force the columns to be those of exactly one y, there is ONE face lattice whose projective classes with names are in bijection with Y; the class of y has a member with all coordinates in a subfield L of R if and only if all columns of y are in L.
(1) Each Q y is a polytope: poly_c. (3) Let (w, sigma) be a realization of the lattice of Q y. The facet forms of w are the cell forms of planar columns a with the polygon condition, the integer columns and the cap conditions;
`rigid` says that a is the column list of some y'; then w is projectively equivalent to Q y' with names: realize. (4) If Q y and Q y' are projectively equivalent with names, the first five columns are 0..4 (from `big`), so all columns agree (columns_eq); a column list determines the set of non-integer columns, so X y = X y', and y = y' by `inj`. Two classes in (3) are equal by proj_two and (4).
(5) Fields: if all x in X y are in L, then Q y itself has all coordinates in L (Qc_in). Conversely a member of the class of y over L gives X y in L by down_c.

3. The engine (PT4.Eng.engine; explicit form PT4.Eng.engine_Qc with h.Q y = Qc of y).

Conclusion: one vertex set V with more than N1 names; polytopes Q y; one face lattice with names; Q y ~ Q y' (projectively, with names) iff y = y'; every realization (w, sigma) of the lattice is equivalent with names to Q y for exactly one y; the class of y has a realization over a subfield L iff every x in X y is in L.

Hand proof, step by step, with the Lean step:
1. Q y is a polytope: PT4.Cls.poly_c.
2. One lattice: by `same` the identity of the names keeps the signs of all caps at all cells; with `grid` for both points the lattice lemma gives a combinatorial isomorphism: PT4.Cls.comb.
3. A realization w of the lattice of Q y: its facet forms are the cell forms of a planar list a with the polygon condition, the integer columns and the cap conditions of C y (completion theorem with property R). `rigid` makes a the column list of some y'; then w ~ Q y' with names: PT4.Cls.realize (stated for an index type J, here J = Y).
4. Separation: if Q y ~ Q y', then the first five columns of both are 0..4 (from `big`: lemma small_of_big, by induction, since a column strictly between t and t+1 is neither an integer nor > 4), so all columns agree (PT4.Cls.columns_eq). A column list determines the set of non-integer columns (lemma X_eq_of_col), so X y = X y', and y = y' by `inj`. Two points in step 3 are equal by PT4.Cls.proj_two and this step.
5. Fields: if X y is in L, then Q y itself has all coordinates in L (PT4.Cls.Qc_in). Conversely, a member over L gives X y in L (PT4.Eng.down_c, Section 4).

Notes on the statements. PU6.IsPolytope, PU6.IsCombIso, PU6.IsProjIso are the definitions. The structure Input lists the hypotheses; the end theorem `engine` gives a vertex set V (more than N1 names) and polytopes Q y, y in Y, with: one face lattice with names; Q y and Q y' projectively equivalent with names exactly if y = y'; every realization (w, sigma) of this lattice is projectively equivalent with names to Q y for exactly one y (so the classes with names are in bijection with Y); the class of y has a realization over L iff X y is in L.

=== STATEMENTS
* Input : Words. The capped free sum of two polygons: the columns are the sides of a convex polygon whose vertices are the points (x, x^2) for the numbers x of a finite list; the rows are the sides of a second polygon, over integers; a cap is one more point, given by an elliptic function F(x,z) = la x^2 + mu z^2 + (linear terms); a cell (x, z) is a hole of the cap if F(x,z) < 0 and a rim cell if F(x,z) = 0; a valid cell is no hole of any cap. A weak system is such data with the conditions that make the sum a polytope; nothing is asked on rigidity. THE ENGINE. The input (`Input`): a set Y of any size and for each y in Y a weak system with the columns X(y) and the caps C(y), such that the number of columns is the same for all y; the grid condition holds at each y; the signs of all caps at all cells are the same for all y; all further columns are > 4; X(y) = X(y') only if y = y'; and each planar list of points that is a convex polygon in the order of the columns, has (k, k^2) at the integer columns k and meets the cap conditions of C(y) is the list of the columns of some y'.
* small_of_big : If all further columns are > 4, the first five columns are 0, 1, 2, 3, 4
-/

/-! # Universal: eng

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith

namespace PT4.Eng

/-! ## 1. Two facts on the column lists -/
theorem cols_nonneg {N1 : ℕ} {X : Finset ℝ} (hg : PT4.Arith.Good N1 X) {x : ℝ} (hx : x ∈ Cols (N1 + 100) X) : 0 ≤ x := by
  rcases hx with h | ⟨k, -, rfl⟩
  · exact (hg x h).1.le
  · exact Nat.cast_nonneg k

/-- if all further columns are > 4, the first five columns are 0, 1, 2, 3, 4 -/
theorem small_of_big {N1 : ℕ} {X : Finset ℝ} (hg : PT4.Arith.Good N1 X) (hb : ∀ x ∈ X, (4 : ℝ) < x) : ∀ t : ℕ, t ≤ 4 → col N1 X t = t := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨u, hu, e⟩ := col_surj hg (x := ((0 : ℕ) : ℝ)) (Or.inr ⟨0, by omega, rfl⟩)
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h] at e; exact e
    · exfalso
      have m := col_mono hg h hu
      rw [e] at m
      have := cols_nonneg hg (col_mem hg (t := 0) (by simp only [nn]; omega))
      push_cast at m
      linarith
  | succ t ih =>
    intro ht
    have i := ih (by omega)
    obtain ⟨u, hu, e⟩ := col_surj hg (x := ((t + 1 : ℕ) : ℝ)) (Or.inr ⟨t + 1, by omega, rfl⟩)
    have tu : t < u := by
      rcases Nat.lt_or_ge t u with q | q
      · exact q
      · exfalso
        rcases Nat.lt_or_eq_of_le q with q | q
        · have := col_mono hg q (by simp only [nn]; omega)
          rw [e, i] at this; push_cast at this; linarith
        · rw [q, i] at e; push_cast at e; linarith
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt tu) with q | q
    · exfalso
      have m1 := col_mono hg (show t < t + 1 by omega) (by omega)
      have m2 := col_mono hg q hu
      rw [i] at m1
      rw [e] at m2
      rcases col_mem hg (t := t + 1) (by omega) with hx | ⟨k, -, hk⟩
      · have := hb _ hx
        push_cast at m2
        have : (t : ℝ) + 1 ≤ 4 := by exact_mod_cast (show t + 1 ≤ 4 by omega)
        linarith
      · rw [hk] at m1 m2
        have a : t < k := by exact_mod_cast m1
        have b : k < t + 1 := by exact_mod_cast m2
        omega
    · rw [← q] at e; exact e

/-! ## 2. The input -/
/-- THE INPUT OF THE ENGINE. Y is any type (the points). For each point y: the further columns X y and the caps C y (index type ι) form a
weak system (`sys`) with c further columns (`card`) on a grid without holes at the border or next to each other (`grid`); the signs of all
caps at all cells are the same for all points (`same`); the further columns are > 4 (`big`); different points have different columns (`inj`);
and the caps force the columns (`rigid`): for each y, every list a of points of the plane that is a convex polygon in the order of the
columns, has the integer columns at (k, k^2) and satisfies the cap conditions of the caps C y, is the list (x, x^2) of the columns of
some point y'. -/
structure Input {Y ι : Type} (N1 M1 c : ℕ) (X : Y → Finset ℝ) (C : Y → ι → Ell) : Prop where
  sys : ∀ y, PT4.Cls.Sys0 N1 M1 (X y) (C y)
  card : ∀ y, (X y).card = c
  grid : ∀ y, PT4.Cls.Grid (N1 + c + 100 + 1) (mm M1) (col N1 (X y)) (fun k => (k : ℝ)) (PT4.Cls.EE N1 M1 c (X y) (C y))
  same : ∀ y y', PT4.Cls.Same (N1 + c + 100 + 1) (mm M1) (col N1 (X y)) (fun k => (k : ℝ)) (col N1 (X y')) (fun k => (k : ℝ))
    (PT4.Cls.EE N1 M1 c (X y) (C y)) (PT4.Cls.EE N1 M1 c (X y') (C y'))
  big : ∀ y, ∀ x ∈ X y, (4 : ℝ) < x
  inj : ∀ y y', X y = X y' → y = y'
  rigid : ∀ (y : Y) (a : ZMod (N1 + c + 100 + 1) → ℝ × ℝ), PT4.Red.Poly a → (∀ t, ∀ k : ℕ, col N1 (X y) t.val = k → a t = PT4.Arith.pt (k : ℝ)) →
    (∀ i : ι, ∃ f g : Fin 3 → ℝ, ∀ t r, PT4.Cls.okc N1 M1 c (X y) (C y) t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (PT4.Arith.pt (r.val : ℝ)) ∧
      (PT4.Arith.aff f (a t) + PT4.Arith.aff g (PT4.Arith.pt (r.val : ℝ)) = 0 ↔ (C y i).F (col N1 (X y) t.val) (r.val : ℝ) = 0)) →
    ∃ y', ∀ t, a t = PT4.Arith.pt (col N1 (X y') t.val)

section

variable {Y ι : Type} [Finite ι] {N1 M1 c : ℕ} {X : Y → Finset ℝ} {C : Y → ι → Ell}

theorem Input.small (h : Input N1 M1 c X C) (y : Y) : ∀ t : ℕ, t ≤ 4 → col N1 (X y) t = t := small_of_big (h.sys y).hX (h.big y)

end

end PT4.Eng
