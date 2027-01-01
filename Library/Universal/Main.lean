/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Universal.Top
public import Library.Universal.Bridge
public import Library.BasicSys.Any
public import Library.Universal.Imp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The classes of the polytope of a system are homeomorphic to its solutions; each non-empty basic set over ℚ is the space of classes of A 4-polytope.
(1) `input_bireg`: for a family of inputs whose points are the points y of a set S in ℝ^ν, let the columns and the cap coefficients be regular over ℚ in y, and let each coordinate of y be a column minus a rational number at a fixed column number. Then Θ : M(v) → S is regular over ℚ in both directions: Q y is regular in y, and the columns of the class of w are the quotients cf w t.
(2) The code of the column number t does not depend on the point (`cd_eq`); so each column is an integer or p + (number at the place p). In the layout the number at the place p is a name of the larger system, and each such name is a polynomial of degree 1 over ℚ in the names of A. The chord caps are quotients in three columns x1 < x3 < x2 with the denominator (x3-x1)(x2-x3); the square caps are polynomials in two names.
(3) By `basic_sys` a basic set S is homeomorphic to the solutions of a system A.Ok by maps that are regular over ℚ in both directions; compose. Regular bijections are homeomorphisms for the quotient topology of M(v).

1. Columns from a realization. f_0 = 0, .., f_4 = 4 and f_t the columns, q_t = f_t + f_(t+1). For a realization w that is projectively equivalent to Q y: vector of vertex x = rho_x Psi(1, w_x), rho_x > 0, Psi linear. D(t,a) = det of (1, w_x) for the column sides t, a and the row sides 0, 1, 2. In the model this determinant is 4(q_a - q_t). With A = D(t,0) D(2,1), B = D(t,1) D(2,0) all factors rho and det Psi cancel in A : B, so 2A - B /= 0 and q_t = (6A - B)/(2A - B); f_(t+1) = q_t - f_t. One formula for EVERY realization.
2. Coordinates of Q y: entry of the vertex vector by the sum of the forms of the valid cells; the set of valid cells is the same for all y. So they are in each class of functions closed under +, *, 1/f that has the columns and the cap coefficients.
3. The caps need no condition. The unit vector u(y) of a cap is the only unit vector that is 0 at the rim cells and >= 0 at the valid cells (cap known from its rim, Layout.ker). This is a closed condition on (y, u), and the sphere is compact; so u is continuous, and the quotient in 2 does not see the length of the vector.
4. `engine_homeo'`: if the topology of Y is that of the columns, M(v) is homeomorphic to Y, class of Q y to y; c over L iff the columns of its point are in L. `code_inducing`: for the code form, the topology of the columns is the topology of the numbers fr y p at the places p.
5. `input_bireg`: Y = S in R^nu, columns and caps regular over Q in y, each y_n = a column minus a rational number: Theta is regular in both directions.

=== STATEMENTS
* poly : a polynomial over ℚ in functions of the class is in the class
* vl_P : The columns of the code form are in the class if the numbers at the places are
-/

/-! # Universal

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith PT4.Cls

namespace PT4.Topo

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G

/-! ## 1. Regular in both directions -/
/-- a polynomial over ℚ in functions of the class is in the class -/
theorem Alg.poly {Y ν : Type} {P : (Y → ℝ) → Prop} (hP : Alg P) {co : Y → ν → ℝ} (h : ∀ n, P fun y => co y n) (p : MvPolynomial ν ℚ) : P fun y => MvPolynomial.aeval (co y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hP.rat a
  | add p q hp hq => simp only [map_add]; exact hP.add hp hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hP.mul hp (h i)

section

variable {Y : Type} {P : (Y → ℝ) → Prop} (hP : Alg P)

include hP

/-- the columns of the code form are in the class if the numbers at the places are -/
theorem vl_P {fr : Y → ℤ → ℝ} (h : ∀ p, P fun y => fr y p) (z : ℤ) : P fun y => vl (fr y) z := by
  have q : ∀ z : ℤ, P fun _ => (z : ℝ) := fun z => by simpa using hP.rat z
  exact hP.add (q _) (hP.mul (q _) (h _))

theorem chord_P {x1 x2 x3 : Y → ℝ} (T : ℤ) (h1 : P x1) (h2 : P x2) (h3 : P x3) (l1 : ∀ y, x1 y < x3 y) (l2 : ∀ y, x3 y < x2 y) : EP P fun y => chord (x1 y) (x2 y) (x3 y) T := by
  have k : ∀ y, (x3 y - x1 y) * (x2 y - x3 y) ≠ 0 := fun y => (mul_pos (sub_pos.2 (l1 y)) (sub_pos.2 (l2 y))).ne'
  have pk := hP.mul (hP.sub h3 h1) (hP.sub h2 h3)
  have four : P fun _ => (4 : ℝ) := by simpa using hP.nat 4
  have two : P fun _ => (2 : ℝ) := by simpa using hP.nat 2
  exact ⟨hP.div hP.one pk k, hP.one, hP.div (hP.div (hP.pow (hP.sub h2 h1) 2) four fun _ => by norm_num) pk k, hP.div (hP.add h1 h2) two fun _ => by norm_num, show P fun _ => (T : ℝ) by simpa using hP.rat T⟩

theorem sqc_P {u w : Y → ℝ} (e T : ℤ) (h1 : P u) (h2 : P w) : EP P fun y => PT4.Gf.sqc e (u y) (w y) T := by
  have n : ∀ k : ℕ, P fun _ => (k : ℝ) := hP.nat
  have n2 : P fun _ => (2 : ℝ) := by simpa using n 2
  have n4 : P fun _ => (4 : ℝ) := by simpa using n 4
  have n12 : P fun _ => (12 : ℝ) := by simpa using n 12
  have n14 : P fun _ => (14 : ℝ) := by simpa using n 14
  have n24 : P fun _ => (24 : ℝ) := by simpa using n 24
  have n25 : P fun _ => (25 : ℝ) := by simpa using n 25
  have ne : P fun _ => (e : ℝ) := by simpa using hP.rat e
  have k : P fun y => PT4.Gf.kq (u y) (w y) := hP.div (hP.mul (hP.add n2 h1) (hP.sub (hP.add n12 h2) h1)) n24 fun _ => by norm_num
  exact ⟨hP.one, k, hP.add (hP.div (hP.pow (hP.add n14 h2) 2) n4 fun _ => by norm_num) (hP.mul n25 k), hP.add ne (hP.div (hP.add n14 h2) n2 fun _ => by norm_num), show P fun _ => (T : ℝ) by simpa using hP.rat T⟩

/-- the caps of a pattern -/
theorem Dat_P {Q R : Type} {D : PT4.Gf.Dat Q R} (O : D.Ok) {fr : Y → ℤ → ℝ} (hf : ∀ y, Fr (fr y)) (h : ∀ p, P fun y => fr y p) (κ : Q ⊕ R) : EP P fun y => D.C (fr y) κ := by
  rcases κ with q | r
  · obtain ⟨a, b, c⟩ := O.ord q
    exact chord_P hP _ (vl_P hP h _) (vl_P hP h _) (vl_P hP h _) (fun y => vl_mono (hf y) a) fun y => vl_mono (hf y) (b.trans c)
  · exact sqc_P hP _ _ (h _) (h _)

theorem fv_P {I K R : Type} [Fintype I] [Fintype K] [Fintype R] (E : PT4.Gf.ES I K R) {v : Y → I → ℝ} (h : ∀ i, P fun y => v y i) (p : ℤ) : P fun y => PT4.Gf.fv E (v y) p := by
  unfold PT4.Gf.fv
  by_cases q : ∃ j : PT4.Gf.Jc I K R, (PT4.Gf.pl j : ℤ) = p
  · simp only [q, dite_true]; exact h _
  · simp only [q, dite_false]; simpa using hP.rat (1 / 2)

theorem ext_P {A : PT4.Ari.Sys} {v : Y → Fin A.n → ℝ} (h : ∀ j, P fun y => v y j) (i : PT4.Gf.In A) : P fun y => PT4.Gf.ext A (v y) i := by
  have r : ∀ q : ℚ, P fun _ => (q : ℝ) := hP.rat
  rcases i with i | t | ⟨s, t⟩
  · exact h i
  · cases t
    · show P fun _ => (1 / 12 : ℝ); simpa using r (1 / 12)
    · show P fun _ => (1 / 6 : ℝ); simpa using r (1 / 6)
    · show P fun _ => (1 / 3 : ℝ); simpa using r (1 / 3)
    · show P fun _ => (1 / 2 : ℝ); simpa using r (1 / 2)
    · show P fun _ => (7 / 12 : ℝ); simpa using r (7 / 12)
    · show P fun _ => (2 / 3 : ℝ); simpa using r (2 / 3)
  · have a := h (A.sq.get s).1
    have b := h (A.sq.get s).2.2
    have n1 : P fun _ => (1 / 6 : ℝ) := by simpa using r (1 / 6)
    have n2 : P fun _ => (5 / 6 : ℝ) := by simpa using r (5 / 6)
    have n3 : P fun _ => (2 : ℝ) := by simpa using r 2
    have n4 : P fun _ => (4 : ℝ) := by simpa using r 4
    have n6 : P fun _ => (6 : ℝ) := by simpa using r 6
    have n7 : P fun _ => (3 : ℝ) := by simpa using r 3
    have n8 : P fun _ => (11 / 12 : ℝ) := by simpa using r (11 / 12)
    cases t
    · exact hP.sub a n1
    · exact hP.sub n2 a
    · exact hP.sub (hP.mul n3 b) hP.one
    · exact hP.sub (hP.mul n3 b) a
    · exact hP.sub (hP.mul n4 b) (hP.mul n3 a)
    · exact hP.sub (hP.sub (hP.mul n6 b) (hP.mul n7 a)) hP.one
    · exact hP.sub (hP.sub (hP.mul n6 b) (hP.mul n7 a)) n8

end

end PT4.Topo
