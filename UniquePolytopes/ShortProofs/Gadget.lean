/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

## Hand proof

This is the short proof of Lemma 12.2. The number F[e] of a function F at a point e inside a grid edge pq is (1 - t) F(p) + t F(q) with 0 < t < 1.

(a) Complete the squares. Each cap is A (x - x0)^2 + C (z - z0)^2 + const with A, C > 0, and all six centres (x0, z0) are inside the box. So on a line x = b or z = b the cap has a least value, and beyond this line it is larger. For the four sides of the box and the six caps the least value is always positive; the smallest of these numbers is 59/4. So each cap is positive outside the open box.

(e) Complete the squares in the ten sums. Each one has a positive least value, and the smallest of these numbers is 16539/2404.

(b) By (a) the cells with a value <= 0 are among the 224 integer cells of the box. Put these cells in the six functions. This gives the zeros in the table, and W_1 and W_2 have no zero at a cell. At the cells of all rims and at (-3, 1) and (4, 1) the least values of R_1, ..., R_4, W_1, W_2 are 0, 0, 0, 0, 120, 36. So these cells are in no hole.
 The caps R_1, ..., R_4 are rigid: let F be a function in the space F that is 0 at the four rim cells of R_i. Subtract the multiple of R_i with the same coefficient of x^2. The difference is a combination of 1, x, z, z^2 that is 0 at the four cells. The determinant of the values of 1, x, z, z^2 at these cells is 102, -38, -42, 144 for i = 1, 2, 3, 4. It is not 0, so the difference is 0.

(c) The definition of F[e] gives the values in the table. The same argument as in (b) works for W_1 and W_2. We take the first four named points in place of the rim cells, and the values F[e] of 1, x, z, z^2 at them. The determinants are 108/5 for W_1 and -168/5 for W_2. So a function that is 0 at the named points is a multiple of the cap.

(d) Let two of the caps, F and G, have the value 0 at a point e inside a grid edge pq.
 No rim contains two neighbouring cells. So F is not 0 at both p and q. The weighted mean of F(p) and F(q) is 0, so these two numbers have strictly opposite signs. The same is true for G. In particular p or q is in the box.
 Each of the first nine sums in (e) is positive at p and q, so it is positive at e. So the pair F, G is not one of these nine pairs. Six pairs are left. The 224 cells of the box meet 478 grid edges. For each edge and each of the six pairs, test whether both caps change the sign, and compare the numbers F(p) / (F(p) - F(q)) and G(p) / (G(p) - G(q)), which are the places t of the two zeros:

 pair: R_1 R_2, R_1 W_2, R_2 W_2, R_3 W_1, R_4 W_1, W_1 W_2
 edges with both sign changes: 2, 2, 3, 4, 2, 6
 equal places: none, s_6, s_7, s_4, s_5, and s_1, s_2, s_3

 So e is one of the seven points.

## Fidelity statement

The printed statement (Lemma 12.2):

The six caps and the seven points have the following properties.

**(a)** The set of all points $(x,z)\in\mathbb R^2$ at which one of the six caps is $\le0$ lies in the open box $-11<x<6$, $-\frac{11}2<z<\frac{17}2$.

**(b)** The rims are as in the table. The caps $R_1,\dots,R_4$ are rigid. No rim cell lies in the hole of one of the six caps, and neither do the cells $(-3,1)$ and $(4,1)$.

**(c)** The values of the six caps at the points $s_1,\dots,s_7$ are those in the table. So at each point two caps have the value $0$, and the other four are positive. Each function in $\mathcal F$ that has the value $0$ at $s_1,s_2,s_3,s_4,s_5$ is a multiple of $W_1$. Each function in $\mathcal F$ that has the value $0$ at $s_1,s_2,s_3,s_6,s_7$ is a multiple of $W_2$.

**(d)** A point inside a grid edge at which two of the six caps have the value $0$ is one of the points $s_1,\dots,s_7$.

**(e)** The following ten functions are positive on $\mathbb R^2$:

$$R_1+R_3,\ R_1+3R_4,\ 4R_1+W_1,\ R_2+R_3,\ R_2+R_4,\ 2R_2+W_1,\ R_3+R_4,\ 2R_3+W_2,\ 3R_4+W_2,\ R_1+R_2+W_2 .$$

The Lean statement and all differences:

- `lem_gadget_short` has the statement of `UniquePolytopes.lem_gadget`, word for word. The last line of this file checks this.
- The six caps are `Cap 0, ..., Cap 5` for R_1, ..., R_4, W_1, W_2. The seven points are numbered from 0, and `sK s`, `sL s`, `sT s` give the grid edge and the place of the point. Table 12.1 is written out in `Rim` and `Val`.
- `FF F` says that F is in the space F: a polynomial of degree at most 2 in x plus one in z.
- `edgeH F k l t` is the value F[e] at the point (k + t, l), and `edgeV F k l t` is the value at (k, l + t).
- "In no hole" is `0 ≤ Cap κ' u v`.
- The part "the other four are positive" in (c) is stated for the two caps `κ₁`, `κ₂` with the value 0.
- (d) is stated for both kinds of grid edges. On the vertical ones there is no such point, and the seven points are all on horizontal ones.
- The numbers 59/4 and 16539/2404 and the count 478 are not a part of the statement. The Lean proof shows that the least values are positive.
- AI reader verdict: SAME.

## Results used

Facts from other parts of the library: the integer values of the six caps at the cells, and the coefficients of a function in the space F.
-/

namespace ShortProofs.Gadget

open PL.U3
open PT4.Acn (co Pr Pz)

noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

-- For a boundary x = b, use (x-b)² and the completed square in z.
-- The remaining affine term has the required sign on the exterior half-line.
private theorem inside (i : Fin 6) (x z : ℝ) (h₀ : Cap i x z ≤ 0) :
    -11 < x ∧ x < 6 ∧ -(11 / 2) < z ∧ z < 17 / 2 := by
  have xl := sq_nonneg (x + 11)
  have xr := sq_nonneg (x - 6)
  have zl := sq_nonneg (2 * z + 11)
  have zr := sq_nonneg (2 * z - 17)
  ring_nf at xl xr zl zr
  have h : Cap i x z < 59 / 4 := by linarith only [h₀]
  fin_cases i <;> simp [Cap] at h
  · have X := sq_nonneg (34 * x + 201)
    have Z := sq_nonneg (156 * z - 612)
    ring_nf at X Z
    exact ⟨by linarith only [h, xl, Z], by linarith only [h, xr, Z],
      by linarith only [h, zl, X], by linarith only [h, zr, X]⟩
  · have X := sq_nonneg (38 * x + 39)
    have Z := sq_nonneg (162 * z - 1047)
    ring_nf at X Z
    exact ⟨by linarith only [h, xl, Z], by linarith only [h, xr, Z],
      by linarith only [h, zl, X], by linarith only [h, zr, X]⟩
  · have X := sq_nonneg (14 * x - 41)
    have Z := sq_nonneg (16 * z + 30)
    ring_nf at X Z
    exact ⟨by linarith only [h, xl, Z], by linarith only [h, xr, Z],
      by linarith only [h, zl, X], by linarith only [h, zr, X]⟩
  · have X := sq_nonneg (36 * x + 84)
    have Z := sq_nonneg (10 * z + 19)
    ring_nf at X Z
    exact ⟨by linarith only [h, xl, Z], by linarith only [h, xr, Z],
      by linarith only [h, zl, X], by linarith only [h, zr, X]⟩
  · have X := sq_nonneg (240 * x - 240)
    have Z := sq_nonneg (578 * z - 1141)
    ring_nf at X Z
    exact ⟨by linarith only [h, xl, Z], by linarith only [h, xr, Z],
      by linarith only [h, zl, X], by linarith only [h, zr, X]⟩
  · have X := sq_nonneg (80 * x)
    have Z := sq_nonneg (42 * z - 105)
    ring_nf at X Z
    exact ⟨by linarith only [h, xl, Z], by linarith only [h, xr, Z],
      by linarith only [h, zl, X], by linarith only [h, zr, X]⟩

private def Ten (v : Fin 6 → ℝ) : Prop :=
  0 < v 0 + v 2 ∧ 0 < v 0 + 3 * v 3 ∧ 0 < 4 * v 0 + v 4 ∧
  0 < v 1 + v 2 ∧ 0 < v 1 + v 3 ∧ 0 < 2 * v 1 + v 4 ∧
  0 < v 2 + v 3 ∧ 0 < 2 * v 2 + v 5 ∧ 0 < 3 * v 3 + v 5 ∧
  0 < v 0 + v 1 + v 5

private theorem positiveSums (x z : ℝ) : Ten (fun i => Cap i x z) := by
  unfold Ten
  simp [Cap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals apply lt_of_lt_of_le (show (0 : ℝ) < 16539 / 2404 by norm_num)
  · have X := sq_nonneg (48 * x + 160)
    have Z := sq_nonneg (172 * z - 582)
    ring_nf at X Z ⊢
    linarith only [X, Z]
  · have X := sq_nonneg (142 * x + 453)
    have Z := sq_nonneg (186 * z - 555)
    ring_nf at X Z ⊢
    linarith only [X, Z]
  · have X := sq_nonneg (376 * x + 564)
    have Z := sq_nonneg (1202 * z - 3589)
    ring_nf at X Z ⊢
    linarith only [X, Z]
  · have X := sq_nonneg (52 * x - 2)
    have Z := sq_nonneg (178 * z - 1017)
    ring_nf at X Z ⊢
    linarith only [X, Z]
  · have X := sq_nonneg (74 * x + 123)
    have Z := sq_nonneg (172 * z - 1028)
    ring_nf at X Z ⊢
    linarith only [X, Z]
  · have X := sq_nonneg (316 * x - 162)
    have Z := sq_nonneg (902 * z - 3235)
    ring_nf at X Z ⊢
    linarith only [X, Z]
  · have X := sq_nonneg (50 * x + 43)
    have Z := sq_nonneg (26 * z + 49)
    ring_nf at X Z ⊢
    linarith only [X, Z]
  · have X := sq_nonneg (108 * x - 82)
    have Z := sq_nonneg (74 * z - 45)
    ring_nf at X Z ⊢
    linarith only [X, Z]
  · have X := sq_nonneg (188 * x + 252)
    have Z := sq_nonneg (72 * z - 48)
    ring_nf at X Z ⊢
    linarith only [X, Z]
  · have X := sq_nonneg (152 * x + 240)
    have Z := sq_nonneg (360 * z - 1764)
    ring_nf at X Z ⊢
    linarith only [X, Z]

private theorem bounds {i : Fin 6} {u v : ℤ} (h : Pz i u v ≤ 0) :
    -10 ≤ u ∧ u ≤ 5 ∧ -5 ≤ v ∧ v ≤ 8 := by
  have h' : Cap i u v ≤ 0 := by rw [Cap_Pz]; exact_mod_cast h
  obtain ⟨a, b, c, d⟩ := inside i _ _ h'
  have hu : (-11 : ℤ) < u := by exact_mod_cast a
  have hu' : u < (6 : ℤ) := by exact_mod_cast b
  have hv : (-6 : ℝ) < v := by linarith only [c]
  have hv' : (v : ℝ) < 9 := by linarith only [d]
  have hl : (-6 : ℤ) < v := by exact_mod_cast hv
  have hr : v < (9 : ℤ) := by exact_mod_cast hv'
  omega

private theorem cells : ∀ i : Fin 6, ∀ a : Fin 16, ∀ b : Fin 14,
    let u := (a.val : ℤ) - 10
    let v := (b.val : ℤ) - 5
    Pz i u v = 0 ↔ (u,v) ∈ Rim i := by decide +kernel

private theorem rimData : ∀ i : Fin 6, ∀ p ∈ Rim i,
    Pz i p.1 p.2 = 0 ∧ (p.1 + 1, p.2) ∉ Rim i ∧ (p.1, p.2 + 1) ∉ Rim i := by
  decide +kernel

private theorem zeros (i : Fin 6) (u v : ℤ) : Cap i u v = 0 ↔ (u,v) ∈ Rim i := by
  rw [Cap_Pz]
  constructor
  · intro h
    have e : Pz i u v = 0 := by exact_mod_cast h
    obtain ⟨a,b,c,d⟩ := bounds e.le
    let r : Fin 16 := ⟨(u + 10).toNat, by omega⟩
    let s : Fin 14 := ⟨(v + 5).toNat, by omega⟩
    have er : (r.val : ℤ) - 10 = u := by dsimp [r]; omega
    have es : (s.val : ℤ) - 5 = v := by dsimp [s]; omega
    have t : Pz i ((r.val : ℤ) - 10) ((s.val : ℤ) - 5) = 0 ↔
        ((r.val : ℤ) - 10, (s.val : ℤ) - 5) ∈ Rim i := cells i r s
    rw [er, es] at t
    exact t.mp e
  · intro h
    have e : Pz i u v = 0 := (rimData i (u,v) h).1
    exact_mod_cast e

private def floorVal : Fin 6 → ℤ := ![0,0,0,0,120,36]

private theorem safeCells (i j : Fin 6) (u v : ℤ)
    (h : (u,v) ∈ Rim i ∨ (u,v) = (-3,1) ∨ (u,v) = (4,1)) :
    0 ≤ Cap j u v := by
  have tab : ∀ a b : Fin 6, 0 ≤ floorVal b ∧ floorVal b ≤ Pz b (-3) 1 ∧
      floorVal b ≤ Pz b 4 1 ∧ ∀ p ∈ Rim a, floorVal b ≤ Pz b p.1 p.2 := by
    decide +kernel
  obtain ⟨hn,hl,hr,ht⟩ := tab i j
  rw [Cap_Pz]
  have he : floorVal j ≤ Pz j u v := by
    rcases h with h | h | h
    · exact ht (u,v) h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact hl
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact hr
  exact_mod_cast hn.trans he

private theorem pointValues (i : Fin 6) (s : Fin 7) :
    edgeH (Cap i) (sK s) (sL s) (sT s) = Val i s := by
  fin_cases i <;> fin_cases s <;> simp [edgeH, Cap, sK, sL, sT, Val] <;> norm_num

private def firstCap : Fin 7 → Fin 6 := ![4,4,4,2,3,0,1]
private def secondCap : Fin 7 → Fin 6 := ![5,5,5,4,4,5,5]

private theorem column (s : Fin 7) (i : Fin 6) :
    (i = firstCap s ∨ i = secondCap s → edgeH (Cap i) (sK s) (sL s) (sT s) = 0) ∧
    (i ≠ firstCap s → i ≠ secondCap s → 0 < edgeH (Cap i) (sK s) (sL s) (sT s)) := by
  rw [pointValues]
  fin_cases s <;> fin_cases i <;> simp [firstCap, secondCap, Val] <;> norm_num

-- Subtract row zero and expand the resulting three by three determinant.
private def minor3 (a b c d e f g h i : ℝ) : ℝ :=
  a * (e*i - f*h) + b * (f*g - d*i) + c * (d*h - e*g)

private theorem solveThree {a b c d e f g h i X Y Z : ℝ}
    (hne : minor3 a b c d e f g h i ≠ 0)
    (r : a*X + b*Y + c*Z = 0) (s : d*X + e*Y + f*Z = 0)
    (t : g*X + h*Y + i*Z = 0) : X = 0 ∧ Y = 0 ∧ Z = 0 := by
  have x : minor3 a b c d e f g h i * X = 0 := by
    unfold minor3
    linear_combination (e*i - f*h)*r + (c*h - b*i)*s + (b*f - c*e)*t
  have y : minor3 a b c d e f g h i * Y = 0 := by
    unfold minor3
    linear_combination (f*g - d*i)*r + (a*i - c*g)*s + (c*d - a*f)*t
  have z : minor3 a b c d e f g h i * Z = 0 := by
    unfold minor3
    linear_combination (d*h - e*g)*r + (b*g - a*h)*s + (a*e - b*d)*t
  exact ⟨(mul_eq_zero.mp x).resolve_left hne, (mul_eq_zero.mp y).resolve_left hne,
    (mul_eq_zero.mp z).resolve_left hne⟩

private def row (S B Q P x z : ℝ) := S + B*x + Q*z + P*z^2

private theorem fourRows {S B Q P : ℝ} (x₀ z₀ x₁ z₁ x₂ z₂ x₃ z₃ D : ℝ)
    (cert : minor3 (x₁-x₀) (z₁-z₀) (z₁^2-z₀^2)
      (x₂-x₀) (z₂-z₀) (z₂^2-z₀^2) (x₃-x₀) (z₃-z₀) (z₃^2-z₀^2) = D)
    (hn : D ≠ 0)
    (h₀ : row S B Q P x₀ z₀ = 0) (h₁ : row S B Q P x₁ z₁ = 0)
    (h₂ : row S B Q P x₂ z₂ = 0) (h₃ : row S B Q P x₃ z₃ = 0) :
    ∀ x z, row S B Q P x z = 0 := by
  unfold row at h₀ h₁ h₂ h₃ ⊢
  have ne : minor3 (x₁-x₀) (z₁-z₀) (z₁^2-z₀^2)
      (x₂-x₀) (z₂-z₀) (z₂^2-z₀^2) (x₃-x₀) (z₃-z₀) (z₃^2-z₀^2) ≠ 0 := by
    rw [cert]
    exact hn
  obtain ⟨b,q,p⟩ := solveThree (X := B) (Y := Q) (Z := P) ne
    (by linear_combination h₁ - h₀) (by linear_combination h₂ - h₀)
    (by linear_combination h₃ - h₀)
  intro x z
  simpa [b,q,p] using h₀

private theorem residual (i : Fin 6) {F : ℝ → ℝ → ℝ} (h : FF F) :
    ∃ k S B Q P : ℝ, ∀ x z, F x z = k * Cap i x z + row S B Q P x z := by
  obtain ⟨A,B,S,P,Q,eq⟩ := FF_coef h
  have nz : ∀ j : Fin 6, co j 0 ≠ 0 := by decide +kernel
  have nz' : (co i 0 : ℝ) ≠ 0 := by exact_mod_cast nz i
  let k := A / (co i 0 : ℝ)
  have ke : k * (co i 0 : ℝ) = A := div_mul_cancel₀ _ nz'
  refine ⟨k, S - k * co i 4, B - k * co i 2, Q - k * co i 3, P - k * co i 1,
    fun x z => ?_⟩
  rw [eq, Cap_Pr]
  unfold Pr row
  linear_combination -(x^2) * ke

private theorem rimSpan (i : Fin 6) (hi : i.val < 4) (F : ℝ → ℝ → ℝ) (hF : FF F)
    (h : ∀ u v : ℤ, Cap i u v = 0 → F u v = 0) :
    ∃ k : ℝ, ∀ x z, F x z = k * Cap i x z := by
  obtain ⟨k,S,B,Q,P,eq⟩ := residual i hF
  have vanish (u v : ℤ) (hu : (u,v) ∈ Rim i) : row S B Q P u v = 0 := by
    have hc := (zeros i u v).mpr hu
    have hf := h u v hc
    simpa [eq, hc] using hf
  have ident : ∀ x z, row S B Q P x z = 0 := by
    fin_cases i
    · refine fourRows (-10) 3 (-5) 6 (-4) 2 (-2) 5 102 (by norm_num [minor3]) (by norm_num) ?_ ?_ ?_ ?_
      · simpa using vanish (-10) 3 (by decide)
      · simpa using vanish (-5) 6 (by decide)
      · simpa using vanish (-4) 2 (by decide)
      · simpa using vanish (-2) 5 (by decide)
    · refine fourRows (-4) 7 (-2) 5 (-1) 8 2 6 (-38) (by norm_num [minor3]) (by norm_num) ?_ ?_ ?_ ?_
      · simpa using vanish (-4) 7 (by decide)
      · simpa using vanish (-2) 5 (by decide)
      · simpa using vanish (-1) 8 (by decide)
      · simpa using vanish 2 6 (by decide)
    · refine fourRows 1 (-3) 3 (-4) 4 0 5 (-1) (-42) (by norm_num [minor3]) (by norm_num) ?_ ?_ ?_ ?_
      · simpa using vanish 1 (-3) (by decide)
      · simpa using vanish 3 (-4) (by decide)
      · simpa using vanish 4 0 (by decide)
      · simpa using vanish 5 (-1) (by decide)
    · refine fourRows (-4) (-2) (-3) 1 (-2) (-5) (-1) 0 144 (by norm_num [minor3]) (by norm_num) ?_ ?_ ?_ ?_
      · simpa using vanish (-4) (-2) (by decide)
      · simpa using vanish (-3) 1 (by decide)
      · simpa using vanish (-2) (-5) (by decide)
      · simpa using vanish (-1) 0 (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  exact ⟨k, fun x z => by rw [eq, ident, add_zero]⟩

-- At a horizontal edge the residual is affine in x.
private theorem pointRow {i : Fin 6} {F : ℝ → ℝ → ℝ} {k S B Q P : ℝ}
    (eq : ∀ x z, F x z = k * Cap i x z + row S B Q P x z)
    (s : Fin 7) (hv : Val i s = 0) (hf : edgeH F (sK s) (sL s) (sT s) = 0) :
    row S B Q P ((sK s : ℝ) + sT s) (sL s) = 0 := by
  have hc := (pointValues i s).trans hv
  unfold edgeH at hc hf
  simp only [eq] at hf
  unfold row at hf ⊢
  linear_combination hf - k * hc

private theorem spanW1 (F : ℝ → ℝ → ℝ) (hF : FF F)
    (h : ∀ s : Fin 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 →
      edgeH F (sK s) (sL s) (sT s) = 0) :
    ∃ k : ℝ, ∀ x z, F x z = k * Cap 4 x z := by
  obtain ⟨k,S,B,Q,P,eq⟩ := residual 4 hF
  have ident : ∀ x z, row S B Q P x z = 0 := by
    refine fourRows (1/10) 0 (-7/4) 3 (7/5) 4 (19/10) 0 (108/5)
      (by norm_num [minor3]) (by norm_num) ?_ ?_ ?_ ?_
    · have e := pointRow eq 0 (by simp [Val]) (h 0 (by simp))
      norm_num [sK, sL, sT] at e ⊢
      exact e
    · have e := pointRow eq 1 (by simp [Val]) (h 1 (by simp))
      norm_num [sK, sL, sT] at e ⊢
      exact e
    · have e := pointRow eq 2 (by simp [Val]) (h 2 (by simp))
      norm_num [sK, sL, sT] at e ⊢
      exact e
    · have e := pointRow eq 3 (by simp [Val]) (h 3 (by simp))
      norm_num [sK, sL, sT] at e ⊢
      exact e
  exact ⟨k, fun x z => by rw [eq, ident, add_zero]⟩

private theorem spanW2 (F : ℝ → ℝ → ℝ) (hF : FF F)
    (h : ∀ s : Fin 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 5 ∨ s = 6 →
      edgeH F (sK s) (sL s) (sT s) = 0) :
    ∃ k : ℝ, ∀ x z, F x z = k * Cap 5 x z := by
  obtain ⟨k,S,B,Q,P,eq⟩ := residual 5 hF
  have ident : ∀ x z, row S B Q P x z = 0 := by
    refine fourRows (1/10) 0 (-7/4) 3 (7/5) 4 (-7/5) 4 (-168/5)
      (by norm_num [minor3]) (by norm_num) ?_ ?_ ?_ ?_
    · have e := pointRow eq 0 (by simp [Val]) (h 0 (by simp))
      norm_num [sK, sL, sT] at e ⊢
      exact e
    · have e := pointRow eq 1 (by simp [Val]) (h 1 (by simp))
      norm_num [sK, sL, sT] at e ⊢
      exact e
    · have e := pointRow eq 2 (by simp [Val]) (h 2 (by simp))
      norm_num [sK, sL, sT] at e ⊢
      exact e
    · have e := pointRow eq 5 (by simp [Val]) (h 5 (by simp))
      norm_num [sK, sL, sT] at e ⊢
      exact e
  exact ⟨k, fun x z => by rw [eq, ident, add_zero]⟩

-- In table order: R₁R₂, R₁W₂, R₂W₂, R₃W₁, R₄W₁, W₁W₂.
private def loCap : Fin 6 → Fin 6 := ![0,0,1,2,3,4]
private def hiCap : Fin 6 → Fin 6 := ![1,5,5,4,4,5]

private theorem partitionPairs : ∀ i j : Fin 6, i < j →
    (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
    (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨
    (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 5) ∨ (i = 3 ∧ j = 5) ∨
    ∃ r, i = loCap r ∧ j = hiCap r := by decide +kernel

private theorem remaining (p q : Fin 6 → ℝ) (hp : Ten p) (hq : Ten q)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) {i j : Fin 6} (ij : i ≠ j)
    (hi : (1-t)*p i + t*q i = 0) (hj : (1-t)*p j + t*q j = 0) :
    ∃ r, (1-t)*p (loCap r) + t*q (loCap r) = 0 ∧
      (1-t)*p (hiCap r) + t*q (hiCap r) = 0 := by
  have order (a b : Fin 6) (ab : a < b)
      (ha : (1-t)*p a + t*q a = 0) (hb : (1-t)*p b + t*q b = 0) :
      ∃ r, a = loCap r ∧ b = hiCap r := by
    obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈,p₉,_⟩ := hp
    obtain ⟨q₁,q₂,q₃,q₄,q₅,q₆,q₇,q₈,q₉,_⟩ := hq
    have h₁ : 0 < 1-t := sub_pos.mpr ht'
    rcases partitionPairs a b ab with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ok
    · exact False.elim ((add_pos (mul_pos h₁ p₁) (mul_pos ht q₁)).ne'
        (by linear_combination ha + hb))
    · exact False.elim ((add_pos (mul_pos h₁ p₂) (mul_pos ht q₂)).ne'
        (by linear_combination ha + 3*hb))
    · exact False.elim ((add_pos (mul_pos h₁ p₃) (mul_pos ht q₃)).ne'
        (by linear_combination 4*ha + hb))
    · exact False.elim ((add_pos (mul_pos h₁ p₄) (mul_pos ht q₄)).ne'
        (by linear_combination ha + hb))
    · exact False.elim ((add_pos (mul_pos h₁ p₅) (mul_pos ht q₅)).ne'
        (by linear_combination ha + hb))
    · exact False.elim ((add_pos (mul_pos h₁ p₆) (mul_pos ht q₆)).ne'
        (by linear_combination 2*ha + hb))
    · exact False.elim ((add_pos (mul_pos h₁ p₇) (mul_pos ht q₇)).ne'
        (by linear_combination ha + hb))
    · exact False.elim ((add_pos (mul_pos h₁ p₈) (mul_pos ht q₈)).ne'
        (by linear_combination 2*ha + hb))
    · exact False.elim ((add_pos (mul_pos h₁ p₉) (mul_pos ht q₉)).ne'
        (by linear_combination 3*ha + hb))
    · exact ok
  rcases lt_or_gt_of_ne ij with h | h
  · obtain ⟨r,rfl,rfl⟩ := order i j h hi hj
    exact ⟨r,hi,hj⟩
  · obtain ⟨r,rfl,rfl⟩ := order j i h hj hi
    exact ⟨r,hj,hi⟩

private def blend (a b : ℤ) (t : ℝ) : ℝ := (1-t)*(a : ℝ) + t*(b : ℝ)

private theorem strictChange {a b : ℤ} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (h : blend a b t = 0) (hn : a = 0 → b ≠ 0) : a*b < 0 := by
  unfold blend at h
  have ha : (a : ℝ) ≠ 0 := by
    intro e
    have hb : t * (b : ℝ) = 0 := by simpa [e] using h
    have eb := (mul_eq_zero.mp hb).resolve_left ht.ne'
    exact hn (by exact_mod_cast e) (by exact_mod_cast eb)
  have eq : (1-t)*(a : ℝ)^2 + t*((a : ℝ)*b) = 0 := by
    linear_combination (a : ℝ) * h
  by_contra! hab
  have h' : 0 ≤ (a : ℝ)*b := by exact_mod_cast hab
  exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') (sq_pos_of_ne_zero ha))
    (mul_nonneg ht.le h')).ne' eq

private theorem sameParameter {a b c d : ℤ} {t : ℝ}
    (h : blend a b t = 0) (h' : blend c d t = 0) :
    a*(c-d) = c*(a-b) := by
  unfold blend at h h'
  have eq : (a : ℝ)*((c : ℝ)-d) = (c : ℝ)*((a : ℝ)-b) := by
    linear_combination ((c : ℝ)-d)*h - ((a : ℝ)-b)*h'
  exact_mod_cast eq

private theorem uniquePlace {a b : ℤ} {t u : ℝ} (hab : a*b < 0)
    (h : blend a b t = 0) (h' : blend a b u = 0) : t = u := by
  have ne : (a : ℝ) - b ≠ 0 := by
    intro e
    have eq : a = b := by exact_mod_cast sub_eq_zero.mp e
    rw [eq] at hab
    exact hab.not_ge (mul_self_nonneg b)
  unfold blend at h h'
  have m : ((a : ℝ) - b) * (t-u) = 0 := by linear_combination h' - h
  exact sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_left ne)

-- Counts before the parameter comparison. The origin of each rectangle
-- includes the extra column or row of edges entering the box.
private def crossings (r : Fin 6) (dx dz : ℤ) (width height : ℕ) : ℕ :=
  ((List.range width).map fun x =>
    ((List.range height).map fun y =>
      let k := (x : ℤ) - 10 - dx
      let l := (y : ℤ) - 5 - dz
      if Pz (loCap r) k l * Pz (loCap r) (k+dx) (l+dz) < 0 ∧
          Pz (hiCap r) k l * Pz (hiCap r) (k+dx) (l+dz) < 0
      then (1 : ℕ) else 0).sum).sum

private theorem crossingCounts : ∀ r : Fin 6,
    crossings r 1 0 17 14 + crossings r 0 1 16 15 = ![2,2,3,4,2,6] r := by
  decide +kernel

-- The two strict sign changes are tested before comparing the fractions.
private theorem horizontalTable : ∀ r : Fin 6, ∀ x : Fin 17, ∀ y : Fin 14,
    let k := (x.val : ℤ) - 11
    let l := (y.val : ℤ) - 5
    let a := Pz (loCap r) k l
    let b := Pz (loCap r) (k+1) l
    let c := Pz (hiCap r) k l
    let d := Pz (hiCap r) (k+1) l
    a*b < 0 → c*d < 0 → a*(c-d) = c*(a-b) →
      ∃ s, k = sK s ∧ l = sL s ∧ (loCap r = firstCap s ∨ loCap r = secondCap s) := by
  decide +kernel

private theorem verticalTable : ∀ r : Fin 6, ∀ x : Fin 16, ∀ y : Fin 15,
    let k := (x.val : ℤ) - 10
    let l := (y.val : ℤ) - 6
    let a := Pz (loCap r) k l
    let b := Pz (loCap r) k (l+1)
    let c := Pz (hiCap r) k l
    let d := Pz (hiCap r) k (l+1)
    a*b < 0 → c*d < 0 → a*(c-d) ≠ c*(a-b) := by
  decide +kernel

private theorem memZero (m : Fin 6) (k l : ℤ) (h : Pz m k l = 0) : (k,l) ∈ Rim m :=
  (zeros m k l).mp (by rw [Cap_Pz, h, Int.cast_zero])

private theorem castH (i : Fin 6) (k l : ℤ) (t : ℝ) :
    edgeH (Cap i) k l t = blend (Pz i k l) (Pz i (k+1) l) t := by
  unfold edgeH blend
  rw [← Cap_Pz, ← Cap_Pz]
  push_cast <;> rfl

private theorem commonH {i j : Fin 6} (ij : i ≠ j) (k l : ℤ) (t : ℝ)
    (ht : 0 < t) (ht' : t < 1)
    (hi : edgeH (Cap i) k l t = 0) (hj : edgeH (Cap j) k l t = 0) :
    ∃ s, k = sK s ∧ l = sL s ∧ t = sT s := by
  obtain ⟨r,ha,hb⟩ := remaining (fun m => Cap m k l) (fun m => Cap m ((k : ℝ)+1) l)
    (positiveSums _ _) (positiveSums _ _) ht ht' ij hi hj
  change edgeH (Cap (loCap r)) k l t = 0 at ha
  change edgeH (Cap (hiCap r)) k l t = 0 at hb
  rw [castH] at ha hb
  have sign (m : Fin 6) (h : blend (Pz m k l) (Pz m (k+1) l) t = 0) :
      Pz m k l * Pz m (k+1) l < 0 := by
    apply strictChange ht ht' h
    intro e f
    have p := memZero m k l e
    exact (rimData m (k,l) p).2.1 (memZero m (k+1) l f)
  have sa := sign (loCap r) ha
  have sb := sign (hiCap r) hb
  have ratio := sameParameter ha hb
  obtain ⟨x,y,rfl,rfl⟩ : ∃ (x : Fin 17) (y : Fin 14),
      k = (x.val : ℤ) - 11 ∧ l = (y.val : ℤ) - 5 := by
    have box : -11 ≤ k ∧ k ≤ 5 ∧ -5 ≤ l ∧ l ≤ 8 := by
      rcases mul_neg_iff.mp sa with ⟨_,hn⟩ | ⟨hn,_⟩ <;>
        obtain ⟨u,v,w,z⟩ := bounds hn.le <;> omega
    exact ⟨⟨(k+11).toNat, by omega⟩, ⟨(l+5).toNat, by omega⟩,
      by simp only; omega, by simp only; omega⟩
  obtain ⟨s,hk,hl,hc⟩ := horizontalTable r x y sa sb ratio
  refine ⟨s,hk,hl,uniquePlace sa ha ?_⟩
  rw [hk, hl, ← castH]
  exact (column s (loCap r)).1 hc

private theorem castV (i : Fin 6) (k l : ℤ) (t : ℝ) :
    edgeV (Cap i) k l t = blend (Pz i k l) (Pz i k (l+1)) t := by
  unfold edgeV blend
  rw [← Cap_Pz, ← Cap_Pz]
  push_cast <;> rfl

private theorem commonV {i j : Fin 6} (ij : i ≠ j) (k l : ℤ) (t : ℝ)
    (ht : 0 < t) (ht' : t < 1)
    (hi : edgeV (Cap i) k l t = 0) (hj : edgeV (Cap j) k l t = 0) :
    False := by
  obtain ⟨r,ha,hb⟩ := remaining (fun m => Cap m k l) (fun m => Cap m k ((l : ℝ)+1))
    (positiveSums _ _) (positiveSums _ _) ht ht' ij hi hj
  change edgeV (Cap (loCap r)) k l t = 0 at ha
  change edgeV (Cap (hiCap r)) k l t = 0 at hb
  rw [castV] at ha hb
  have sign (m : Fin 6) (h : blend (Pz m k l) (Pz m k (l+1)) t = 0) :
      Pz m k l * Pz m k (l+1) < 0 := by
    apply strictChange ht ht' h
    intro e f
    have p := memZero m k l e
    exact (rimData m (k,l) p).2.2 (memZero m k (l+1) f)
  have sa := sign (loCap r) ha
  have sb := sign (hiCap r) hb
  have ratio := sameParameter ha hb
  obtain ⟨x,y,rfl,rfl⟩ : ∃ (x : Fin 16) (y : Fin 15),
      k = (x.val : ℤ) - 10 ∧ l = (y.val : ℤ) - 6 := by
    have box : -10 ≤ k ∧ k ≤ 5 ∧ -6 ≤ l ∧ l ≤ 8 := by
      rcases mul_neg_iff.mp sa with ⟨_,hn⟩ | ⟨hn,_⟩ <;>
        obtain ⟨u,v,w,z⟩ := bounds hn.le <;> omega
    exact ⟨⟨(k+10).toNat, by omega⟩, ⟨(l+6).toNat, by omega⟩,
      by simp only; omega, by simp only; omega⟩
  exact verticalTable r x y sa sb ratio

theorem lem_gadget_short :
    (∀ κ x z, Cap κ x z ≤ 0 → -11 < x ∧ x < 6 ∧ -(11 / 2) < z ∧ z < 17 / 2) ∧
    ((∀ κ, ∀ u v : ℤ, Cap κ u v = 0 ↔ (u, v) ∈ Rim κ) ∧
      (∀ κ : Fin 6, (κ : ℕ) < 4 → ∀ F, FF F → (∀ u v : ℤ, Cap κ u v = 0 → F u v = 0) → ∃ k : ℝ, ∀ x z, F x z = k * Cap κ x z) ∧
      ∀ κ κ' : Fin 6, ∀ u v : ℤ, (u, v) ∈ Rim κ ∨ (u, v) = (-3, 1) ∨ (u, v) = (4, 1) → 0 ≤ Cap κ' u v) ∧
    ((∀ κ s, edgeH (Cap κ) (sK s) (sL s) (sT s) = Val κ s) ∧
      (∀ s, ∃ κ₁ κ₂ : Fin 6, κ₁ ≠ κ₂ ∧ ∀ κ, (κ = κ₁ ∨ κ = κ₂ → edgeH (Cap κ) (sK s) (sL s) (sT s) = 0) ∧ (κ ≠ κ₁ → κ ≠ κ₂ → 0 < edgeH (Cap κ) (sK s) (sL s) (sT s))) ∧
      (∀ F, FF F → (∀ s : Fin 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 → edgeH F (sK s) (sL s) (sT s) = 0) → ∃ k : ℝ, ∀ x z, F x z = k * Cap 4 x z) ∧
      ∀ F, FF F → (∀ s : Fin 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 5 ∨ s = 6 → edgeH F (sK s) (sL s) (sT s) = 0) → ∃ k : ℝ, ∀ x z, F x z = k * Cap 5 x z) ∧
    (∀ κ κ' : Fin 6, κ ≠ κ' → ∀ (k l : ℤ) (t : ℝ), 0 < t → t < 1 →
      (edgeH (Cap κ) k l t = 0 → edgeH (Cap κ') k l t = 0 → ∃ s, k = sK s ∧ l = sL s ∧ t = sT s) ∧ ¬(edgeV (Cap κ) k l t = 0 ∧ edgeV (Cap κ') k l t = 0)) ∧
    ∀ x z, 0 < Cap 0 x z + Cap 2 x z ∧ 0 < Cap 0 x z + 3 * Cap 3 x z ∧ 0 < 4 * Cap 0 x z + Cap 4 x z ∧ 0 < Cap 1 x z + Cap 2 x z ∧ 0 < Cap 1 x z + Cap 3 x z ∧
      0 < 2 * Cap 1 x z + Cap 4 x z ∧ 0 < Cap 2 x z + Cap 3 x z ∧ 0 < 2 * Cap 2 x z + Cap 5 x z ∧ 0 < 3 * Cap 3 x z + Cap 5 x z ∧ 0 < Cap 0 x z + Cap 1 x z + Cap 5 x z := by
  have distinct : ∀ s, firstCap s ≠ secondCap s := by decide +kernel
  exact ⟨inside, ⟨zeros, rimSpan, safeCells⟩,
    ⟨pointValues, fun s => ⟨firstCap s, secondCap s, distinct s, column s⟩, spanW1, spanW2⟩,
    fun _ _ ij k l t ht ht' => ⟨commonH ij k l t ht ht',
      fun h => commonV ij k l t ht ht' h.1 h.2⟩,
    fun x z => positiveSums x z⟩

end

end ShortProofs.Gadget

/-! Lean checks here that this is the statement of the theorem of `Statements.lean`, word for word. -/

example : type_of% @UniquePolytopes.lem_gadget := @ShortProofs.Gadget.lem_gadget_short
