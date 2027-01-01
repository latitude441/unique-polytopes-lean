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

This is the short proof of Proposition 9.1. We write alpha_k for the point of the column k in the plane E_V, and beta_k for the point of the row k in the plane E_U. The points alpha_0, ..., alpha_N are vertices of a convex polygon, so no three of them are on a line. The same is true for the points beta_k.

1. The functions of a cap. For a vertex w of Q that belongs to a cap, Proposition 8.2 gives affine functions f on E_V and g on E_U such that f(alpha_t) + g(beta_r) is 0 at the open cells of the rim and positive at the other open cells. If the rim has open cells in three different rows and in three different columns, f and g are not constant. This is the case for all caps of Table 9.1.

2. Parallels. Put e_i = alpha_(i+1) - alpha_i. The rim of D(i, .) gives f(alpha_i) = f(alpha_(i+1)) and f(alpha_(i-1)) = f(alpha_(i+2)). So alpha_(i+2) - alpha_(i-1) is parallel to e_i for 1 <= i <= N - 2. The rim of X(i, .) shows that alpha_(i+2) - alpha_(i-2) is parallel to alpha_(i+1) - alpha_(i-1) for 2 <= i <= N - 2.

3. The common number kappa. By the first parallels e_(i-1) + e_i + e_(i+1) is a multiple of e_i, so e_(i-1) + e_(i+1) = k_i e_i for some number k_i. By the second parallels (e_(i-2) + e_(i+1)) + (e_(i-1) + e_i) is a multiple of e_(i-1) + e_i. Here e_(i-2) = k_(i-1) e_(i-1) - e_i and e_(i+1) = k_i e_i - e_(i-1), so the first bracket is (k_(i-1) - 1) e_(i-1) + (k_i - 1) e_i. The vectors e_(i-1) and e_i are independent, so k_(i-1) = k_i. So all k_i are equal to one number kappa, and
 e_(i-1) + e_(i+1) = kappa e_i, and alpha_(i+2) - alpha_(i-2) = kappa (alpha_(i+1) - alpha_(i-1)).
 The number kappa is not 0, because alpha_(i+2) and alpha_(i-2) are different points. It is not -1, because alpha_(i+2) and alpha_(i-1) are different points. In the same way the rows have a number kappa'.

4. Values on a line. Let f be an affine function on E_V that is not constant, let 4 <= h <= N - 4, and put a_k = f(alpha_(h+k)) - f(alpha_h). Suppose that a_(-j) = a_j for j = 1 or for j = 2. For j = 2 the second equation of 3 gives a_2 - a_(-2) = kappa (a_1 - a_(-1)), and kappa is not 0. So in both cases a_(-1) = a_1 = y. The number y is not 0, since the three points are not on a line of the form f = constant. The number a_(k-1) + a_(k+1) - kappa a_k does not depend on k, because its differences are 0 by the first equation of 3. At k = 0 it is 2y. So a_(k+1) = 2y + kappa a_k - a_(k-1), and in the same way to the left. This gives
 a_(±1) = y, a_(±2) = (kappa + 2) y, a_(±3) = (kappa + 1)^2 y, a_(±4) = kappa^2 (kappa + 2) y.

5. The caps L_1 and L_2. Let f, g be the functions of L_1(c, c') and f*, g* those of L_2(d, c'). Write g_k and g*_k for the values of g and g* at beta_(c'+k) and beta_(c'-k), k = 2, 7, 8. The rims show that these two values are equal. We have g_7 ≠ g_8, because otherwise g would have the same value at four vertices of a convex polygon. The same is true for g*. By the rim of L_1 the values of f at the columns c, c ± 1, c ± 2 are -g_8, -g_7, -g_2. So 4 at h = c gives (g_2 - g_8) / (g_7 - g_8) = kappa + 2. By the rim of L_2 the values of f* at d, d ± 2, d ± 4 are -g*_8, -g*_7, -g*_2. So 4 at h = d gives (g*_2 - g*_8) / (g*_7 - g*_8) = kappa^2 (kappa + 2) / (kappa + 2) = kappa^2.
 The functions g and g* both have one value at the two points beta_(c'±2). So they have parallel level lines, and g* is an affine function of g. The two quotients are equal, and kappa^2 = kappa + 2. Since kappa ≠ -1, we get kappa = 2.

6. The columns. For kappa = 2 the edges e_i form an arithmetic progression, so alpha_k = alpha_0 + k e_0 + (k (k - 1) / 2)(e_1 - e_0). The vectors e_0 and e_1 are independent. So there is an affine bijection from R^2 to E_V with (k, k^2) to alpha_k.

7. The rows. Let f, g be the functions of L_3(e, e'). By 6 the number f(alpha_(e+k)) is a polynomial of degree at most 2 in k. It has equal values at k = 2 and k = -2, so it is a k^2 + b with a ≠ 0. By the rim of L_3 the values of g at the rows e', e' ± 1, e' ± 2 are the numbers -f at the columns e ± 8, e ± 7, e ± 2. The row version of 4 gives kappa' + 2 = (4 - 64) / (49 - 64) = 4, so kappa' = 2. The argument of 6 gives the affine bijection for the rows.

## Fidelity statement

The printed statement (Proposition 9.1):

Let $P$ and $Q$ be as in Proposition 8.2. We write $\alpha_x$ and $\beta_z$ for the points of the column $x$ and of the row $z$. Suppose that $\mathcal C$ contains the following caps, that all points in the third column of Table 9.1 are cells for these caps, and that these cells are open:
a cap $D(i,\cdot)$ for each $i=1,\dots,N-2$ and a cap $X(i,\cdot)$ for each $i=2,\dots,N-2$;
a cap $D'(\cdot,j)$ for each $j=1,\dots,M-2$ and a cap $X'(\cdot,j)$ for each $j=2,\dots,M-2$;
and three level caps $L_1(c,c')$, $L_2(d,c')$, $L_3(e,e')$ with integers $c,d,c',e,e'$ such that $4\le c,d\le N-4$, $8\le c'\le M-8$, $8\le e\le N-8$, $4\le e'\le M-4$.
Then there are affine bijections $\mathbb R^2\to E_V$ with $(k,k^2)\mapsto\alpha_k$ for $k=0,\dots,N$, and $\mathbb R^2\to E_U$ with $(k,k^2)\mapsto\beta_k$ for $k=0,\dots,M$.

The Lean statement and all differences:

- `prop_integer_short` has the statement of `UniquePolytopes.prop_integer`, word for word. The last line of this file checks this.
- The setting is that of Proposition 8.2: the polytope `p`, the polytope `q` with the isomorphism `σ`, the forms `ψ`, the vector `o` and the restrictions `α` and `β`. The Lean statement holds for each choice of them.
- `hcol` and `hrow` say that the integers 0, ..., N are columns and 0, ..., M are rows. There can be other columns and rows.
- `HasCap` says that the function of Table 9.1 is in the set of caps, and that each point of the third column of the table is an open cell. For the caps D and X the free centre coordinate `j` is a real number, and for D' and X' it is `i`. The paper has a cell in this place, so the Lean hypothesis asks for less.
- "An affine bijection from R^2 to E_V" is an injective affine map whose image is exactly the plane E_V.
- AI reader verdict: SAME.

## Results used

Facts from other parts of the library: the convex polygon of Proposition 8.2 (b), the functions f and g of a cap, the fact that no three vertices of a convex polygon are on a line, and the coordinates of the plane E_V.
-/

namespace ShortProofs.IntegerPoints

open Module PT4.Arith PT4.PapForm PaperU
open PT4.Red (Poly poly_nc nc_of_poly)
open PT4.Red.Int (af NC Cap ncross nsame)

set_option maxHeartbeats 4000000

noncomputable section

private abbrev Form := ℝ × ℝ × ℝ
private def moving (f : Form) : Prop := ¬ (f.2.1 = 0 ∧ f.2.2 = 0)
private def valAt (X Y : ℤ → ℝ) (f : Form) (i : ℤ) := af f (X i) (Y i)

private def parallelAt (X Y : ℤ → ℝ) (i j k l : ℤ) : Prop :=
  ∃ f : Form, moving f ∧ valAt X Y f i = valAt X Y f j ∧
    valAt X Y f k = valAt X Y f l

private def stepAt (A : ℤ → ℝ) (r : ℝ) (i : ℤ) : Prop :=
  A i - A (i - 1) + (A (i + 2) - A (i + 1)) = r * (A (i + 1) - A i)

private def edges (X Y : ℤ → ℝ) (N : ℤ) (r : ℝ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ N - 2 → stepAt X r i ∧ stepAt Y r i

section
variable {X Y U V : ℤ → ℝ} {N M : ℤ} {r : ℝ}

private theorem flat_of_three (h : NC X Y 0 N) {f : Form} {i j k : ℤ}
    (hi : 0 ≤ i ∧ i ≤ N) (hj : 0 ≤ j ∧ j ≤ N) (hk : 0 ≤ k ∧ k ≤ N)
    (d : i ≠ j ∧ j ≠ k ∧ i ≠ k)
    (a : valAt X Y f i = valAt X Y f j) (b : valAt X Y f j = valAt X Y f k) :
    f.2.1 = 0 ∧ f.2.2 = 0 := by
  simp only [valAt, af] at a b
  exact h i j k hi.1 hi.2 hj.1 hj.2 hk.1 hk.2 d.1 d.2.1 d.2.2 f.2.1 f.2.2
    (by linarith only [a]) (by linarith only [b])

private theorem project_step {i : ℤ} (f : Form) (sx : stepAt X r i)
    (sy : stepAt Y r i) : stepAt (valAt X Y f) r i := by
  unfold stepAt at sx sy ⊢
  simp only [valAt, af]
  linear_combination f.2.1 * sx + f.2.2 * sy

private theorem multiple {a b c d : ℝ} (nz : ¬ (a = 0 ∧ b = 0))
    (h : a * d - b * c = 0) : ∃ t : ℝ, c = t * a ∧ d = t * b := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun e => nz ⟨ha, e⟩
    refine ⟨d / b, ?_, (div_mul_cancel₀ d hb).symm⟩
    rw [ha, mul_zero]
    rw [ha, zero_mul] at h
    exact (mul_eq_zero.mp (show b * c = 0 by linarith)).resolve_left hb
  · refine ⟨c / a, (div_mul_cancel₀ c ha).symm, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff ha]
    linear_combination h

-- The two chords on a D rim have one normal. Use the middle edge as direction.
private theorem local_step (h : NC X Y 0 N) {i : ℤ} (hi : 1 ≤ i) (hi' : i ≤ N - 2)
    (D : parallelAt X Y i (i + 1) (i - 1) (i + 2)) :
    ∃ t : ℝ, stepAt X t i ∧ stepAt Y t i := by
  obtain ⟨f, hf, a, b⟩ := D
  have nz : ¬ (X (i + 1) - X i = 0 ∧ Y (i + 1) - Y i = 0) := by
    rintro ⟨u, v⟩
    exact nsame h (i := i + 1) (j := i) (k := i - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) ⟨sub_eq_zero.mp u, sub_eq_zero.mp v⟩
  simp only [valAt, af] at a b
  unfold stepAt
  apply multiple nz
  exact PT4.Red.Int.par (v := f.2.1) (w := f.2.2)
    (u1 := X (i + 1) - X i) (u2 := Y (i + 1) - Y i)
    (s1 := X i - X (i - 1) + (X (i + 2) - X (i + 1)))
    (s2 := Y i - Y (i - 1) + (Y (i + 2) - Y (i + 1)))
    (by linear_combination -a) (by linear_combination a - b) hf

-- On the X rim the inner chord has equal endpoint values. Its two
-- half differences are opposite and nonzero, so the coefficients agree.
private theorem adjacent (h : NC X Y 0 N) {i : ℤ} (hi : 2 ≤ i) (hi' : i ≤ N - 2)
    (H : parallelAt X Y (i - 1) (i + 1) (i - 2) (i + 2))
    {s t : ℝ} (p : stepAt X s (i - 1) ∧ stepAt Y s (i - 1))
    (q : stepAt X t i ∧ stepAt Y t i) : t = s := by
  obtain ⟨f, hf, a, b⟩ := H
  have nz : valAt X Y f i - valAt X Y f (i - 1) ≠ 0 := by
    intro z
    have e := sub_eq_zero.mp z
    exact hf (flat_of_three h (f := f) (i := i-1) (j := i) (k := i+1)
      (by omega) (by omega) (by omega) (by omega) e.symm (e.trans a))
  have u := project_step f p.1 p.2
  have v := project_step f q.1 q.2
  unfold stepAt at u v
  rw [show i - 1 - 1 = i - 2 by omega, show i - 1 + 2 = i + 1 by omega,
    show i - 1 + 1 = i by omega] at u
  have z : (t - s) * (valAt X Y f i - valAt X Y f (i - 1)) = 0 := by
    linear_combination u + v + b - t * a
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right nz)

private theorem by_steps {K : ℤ} (P : ℤ → Prop) (p : P 0)
    (step : ∀ i, 0 ≤ i → i < K → P i → P (i + 1)) :
    ∀ i, 0 ≤ i → i ≤ K → P i := by
  have allNat : ∀ j : ℕ, (j : ℤ) ≤ K → P (j : ℤ) := by
    intro j
    induction j with
    | zero => intro _; simpa using p
    | succ j ih =>
      intro hj
      rw [Nat.cast_succ] at hj ⊢
      exact step (j : ℤ) (by omega) (by omega) (ih (by omega))
  intro i a b
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = (j : ℤ) := ⟨i.toNat, by omega⟩
  exact allNat j b

private theorem common_parameter (h : NC X Y 0 N) (hN : 4 ≤ N)
    (D : ∀ i, 1 ≤ i → i ≤ N - 2 → parallelAt X Y i (i + 1) (i - 1) (i + 2))
    (H : ∀ i, 2 ≤ i → i ≤ N - 2 → parallelAt X Y (i - 1) (i + 1) (i - 2) (i + 2)) :
    ∃ t : ℝ, t ≠ 0 ∧ t ≠ -1 ∧ edges X Y N t := by
  have loc : ∀ i : ℤ, ∃ t : ℝ, 1 ≤ i → i ≤ N - 2 → stepAt X t i ∧ stepAt Y t i := by
    intro i
    by_cases ok : 1 ≤ i ∧ i ≤ N - 2
    · obtain ⟨t, ht⟩ := local_step h ok.1 ok.2 (D i ok.1 ok.2)
      exact ⟨t, fun _ _ => ht⟩
    · exact ⟨0, fun a b => (ok ⟨a, b⟩).elim⟩
  choose t ht using loc
  have same : ∀ j : ℤ, 0 ≤ j → j ≤ N - 3 → t (j + 1) = t 1 := by
    refine by_steps (K := N - 3) (fun j => t (j + 1) = t 1) (by simp) ?_
    intro j lo hi ih
    have a := adjacent h (i := j + 1 + 1) (by omega) (by omega)
      (H (j + 1 + 1) (by omega) (by omega))
      (ht (j + 1 + 1 - 1) (by omega) (by omega)) (ht (j + 1 + 1) (by omega) (by omega))
    rw [show j + 1 + 1 - 1 = j + 1 by omega] at a
    exact a.trans ih
  have E : edges X Y N (t 1) := by
    intro i a b
    have eq := same (i - 1) (by omega) (by omega)
    rw [show i - 1 + 1 = i by omega] at eq
    rw [← eq]
    exact ht i a b
  obtain ⟨x1, y1⟩ := E 1 (by omega) (by omega)
  obtain ⟨x2, y2⟩ := E 2 (by omega) (by omega)
  unfold stepAt at x1 y1 x2 y2
  rw [show (1 : ℤ) - 1 = 0 by omega, show (1 : ℤ) + 2 = 3 by omega,
    show (1 : ℤ) + 1 = 2 by omega] at x1 y1
  rw [show (2 : ℤ) - 1 = 1 by omega, show (2 : ℤ) + 2 = 4 by omega,
    show (2 : ℤ) + 1 = 3 by omega] at x2 y2
  refine ⟨t 1, ?_, ?_, E⟩
  · intro z
    rw [z] at x1 y1 x2 y2
    exact nsame h (i := 0) (j := 4) (k := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) ⟨by linarith only [x1,x2], by linarith only [y1,y2]⟩
  · intro z
    rw [z] at x1 y1
    exact nsame h (i := 0) (j := 3) (k := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) ⟨by linarith only [x1], by linarith only [y1]⟩

-- Subtracting the value at the centre changes this expression by a constant.
private def bend (A : ℤ → ℝ) (r : ℝ) (i : ℤ) :=
  A (i - 1) + A (i + 1) - r * A i

private theorem bend_next {A : ℤ → ℝ} {i : ℤ} (s : stepAt A r i) :
    bend A r (i + 1) = bend A r i := by
  unfold stepAt at s
  unfold bend
  rw [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega]
  linear_combination s

private theorem level_values (h : NC X Y 0 N) (hr : r ≠ 0) (E : edges X Y N r)
    {c : ℤ} (hc : 4 ≤ c ∧ c ≤ N - 4) {f : Form} (hf : moving f)
    (hsym : valAt X Y f (c - 1) = valAt X Y f (c + 1) ∨
      valAt X Y f (c - 2) = valAt X Y f (c + 2)) :
    valAt X Y f (c + 1) - valAt X Y f c ≠ 0 ∧
    valAt X Y f (c + 2) - valAt X Y f c =
      (r + 2) * (valAt X Y f (c + 1) - valAt X Y f c) ∧
    valAt X Y f (c + 4) - valAt X Y f c =
      r ^ 2 * (valAt X Y f (c + 2) - valAt X Y f c) := by
  let A := valAt X Y f
  have nextB : ∀ i, 1 ≤ i → i ≤ N - 2 → bend A r (i + 1) = bend A r i := by
    intro i a b
    obtain ⟨u, v⟩ := E i a b
    exact bend_next (project_step f u v)
  have bm := nextB (c - 1) (by omega) (by omega)
  rw [show c - 1 + 1 = c by omega] at bm
  have b1 := nextB c (by omega) (by omega)
  have b2 := (nextB (c + 1) (by omega) (by omega)).trans b1
  rw [show c + 1 + 1 = c + 2 by omega] at b2
  have b3 := (nextB (c + 2) (by omega) (by omega)).trans b2
  rw [show c + 2 + 1 = c + 3 by omega] at b3
  unfold bend at bm b1 b2 b3
  rw [show c - 1 - 1 = c - 2 by omega, show c - 1 + 1 = c by omega] at bm
  rw [show c + 1 - 1 = c by omega, show c + 1 + 1 = c + 2 by omega] at b1
  rw [show c + 2 - 1 = c + 1 by omega, show c + 2 + 1 = c + 3 by omega] at b2
  rw [show c + 3 - 1 = c + 2 by omega, show c + 3 + 1 = c + 4 by omega] at b3
  change A (c - 1) = A (c + 1) ∨ A (c - 2) = A (c + 2) at hsym
  have eq1 : A (c - 1) = A (c + 1) := by
    rcases hsym with e | e
    · exact e
    · have z : r * (A (c - 1) - A (c + 1)) = 0 := by
        linear_combination bm + b1 + e
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hr)
  have eq2 : A (c + 2) - A c = (r + 2) * (A (c + 1) - A c) := by
    linear_combination b1 + eq1
  refine ⟨?_, eq2, ?_⟩
  · intro z
    have e : A (c + 1) = A c := sub_eq_zero.mp z
    exact hf (flat_of_three h (f := f) (i := c - 1) (j := c) (k := c + 1)
      (by omega) (by omega) (by omega) (by omega) (eq1.trans e) e.symm)
  · change A (c + 4) - A c = r ^ 2 * (A (c + 2) - A c)
    linear_combination b3 + r * b2 - eq2 + (r + 1) * eq1

-- Six cells suffice for each level cap. For L3 the first coordinate is the row.
private def strip (c t a b : ℤ) : List (ℤ × ℤ) :=
  [(c,t+8), (c+a,t+7), (c-a,t+7), (c+a,t-7), (c+b,t+2), (c+b,t-2)]

private def levelDiff (A : ℤ → ℝ) (t k : ℤ) := A (t + k) - A (t + 8)

private theorem read_strip (h : NC X Y 0 N) (h' : NC U V 0 M)
    {c t a b : ℤ} (hc : 4 ≤ c ∧ c ≤ N - 4) (ht : 8 ≤ t ∧ t ≤ M - 8)
    (ha : 1 ≤ a ∧ a ≤ 2) (C : Cap X Y U V (strip c t a b)) :
    ∃ f g : Form, moving f ∧
      valAt X Y f (c - a) = valAt X Y f (c + a) ∧
      valAt U V g (t - 2) = valAt U V g (t + 2) ∧
      levelDiff (valAt U V g) t 7 ≠ 0 ∧
      levelDiff (valAt U V g) t 7 = valAt X Y f c - valAt X Y f (c + a) ∧
      levelDiff (valAt U V g) t 2 = valAt X Y f c - valAt X Y f (c + b) := by
  obtain ⟨f, g, rim, nonzero⟩ := C
  let F := valAt X Y f
  let G := valAt U V g
  have p : F c + G (t + 8) = 0 := rim (c,t+8) (by simp [strip])
  have q : F (c+a) + G (t+7) = 0 := rim (c+a,t+7) (by simp [strip])
  have s : F (c-a) + G (t+7) = 0 := rim (c-a,t+7) (by simp [strip])
  have u : F (c+a) + G (t-7) = 0 := rim (c+a,t-7) (by simp [strip])
  have v : F (c+b) + G (t+2) = 0 := rim (c+b,t+2) (by simp [strip])
  have w : F (c+b) + G (t-2) = 0 := rim (c+b,t-2) (by simp [strip])
  have neq : G (t+7) - G (t+8) ≠ 0 := by
    intro z
    obtain ⟨fx, fy⟩ := flat_of_three h (f := f) (i := c-a) (j := c+a) (k := c)
      (by omega) (by omega) (by omega) (by omega)
      (show F (c-a) = F (c+a) by linarith only [q,s])
      (show F (c+a) = F c by linarith only [p,q,z])
    obtain ⟨gx, gy⟩ := flat_of_three h' (f := g) (i := t-7) (j := t+7) (k := t+8)
      (by omega) (by omega) (by omega) (by omega)
      (show G (t-7) = G (t+7) by linarith only [q,u]) (sub_eq_zero.mp z)
    apply nonzero
    refine ⟨fx, fy, gx, gy, ?_⟩
    simpa [F, G, valAt, af, fx, fy, gx, gy] using p
  have m : moving f := by
    rintro ⟨fx, fy⟩
    have eq : F c = F (c+a) := by simp [F, valAt, af, fx, fy]
    exact neq (by linarith only [p,q,eq])
  exact ⟨f, g, m, show F (c-a) = F (c+a) by linarith only [q,s],
    show G (t-2) = G (t+2) by linarith only [v,w], neq,
    show G (t+7) - G (t+8) = F c - F (c+a) by linarith only [p,q],
    show G (t+2) - G (t+8) = F c - F (c+b) by linarith only [p,v]⟩

-- Scale the two affine functions to agree at +2 and +8 after translation.
-- They then agree at -2 too, so noncollinearity forces equality everywhere.
private theorem shared_line (h : NC U V 0 M) {t : ℤ} (ht : 8 ≤ t ∧ t ≤ M - 8)
    {f g : Form} (hf : valAt U V f (t-2) = valAt U V f (t+2))
    (hg : valAt U V g (t-2) = valAt U V g (t+2)) :
    levelDiff (valAt U V f) t 2 * levelDiff (valAt U V g) t 7 =
      levelDiff (valAt U V g) t 2 * levelDiff (valAt U V f) t 7 := by
  let a := levelDiff (valAt U V f) t 2
  let b := levelDiff (valAt U V g) t 2
  let w : Form := (0, a * g.2.1 - b * f.2.1, a * g.2.2 - b * f.2.2)
  have lin : ∀ i j, valAt U V w i - valAt U V w j =
      a * (valAt U V g i - valAt U V g j) - b * (valAt U V f i - valAt U V f j) := by
    intro i j
    simp only [w, valAt, af]
    ring
  have eq : valAt U V w (t-2) = valAt U V w (t+2) := by
    apply sub_eq_zero.mp
    rw [lin, hf, hg]
    ring
  have eq' : valAt U V w (t+2) = valAt U V w (t+8) := by
    apply sub_eq_zero.mp
    rw [lin]
    change a * b - b * a = 0
    ring
  obtain ⟨wx, wy⟩ := flat_of_three h (f := w) (i := t-2) (j := t+2) (k := t+8)
    (by omega) (by omega) (by omega) (by omega) eq eq'
  apply sub_eq_zero.mp
  change a * (valAt U V g (t+7) - valAt U V g (t+8)) -
    b * (valAt U V f (t+7) - valAt U V f (t+8)) = 0
  rw [← lin]
  simp [valAt, af, wx, wy]

private theorem column_parameter (h : NC X Y 0 N) (h' : NC U V 0 M)
    (hr : r ≠ 0) (hm : r ≠ -1) (E : edges X Y N r)
    {c d t : ℤ} (hc : 4 ≤ c ∧ c ≤ N - 4) (hd : 4 ≤ d ∧ d ≤ N - 4)
    (ht : 8 ≤ t ∧ t ≤ M - 8) (L : Cap X Y U V (strip c t 1 2))
    (L' : Cap X Y U V (strip d t 2 4)) : r = 2 := by
  obtain ⟨f,g,m,s,l,n,p,q⟩ := read_strip h h' hc ht (by omega) L
  obtain ⟨f',g',m',s',l',n',p',q'⟩ := read_strip h h' hd ht (by omega) L'
  obtain ⟨-, v, -⟩ := level_values h hr E hc m (.inl s)
  obtain ⟨-, -, v'⟩ := level_values h hr E hd m' (.inr s')
  have a : levelDiff (valAt U V g) t 2 = (r+2) * levelDiff (valAt U V g) t 7 := by
    rw [p, q]
    linear_combination -v
  have b : levelDiff (valAt U V g') t 2 = r^2 * levelDiff (valAt U V g') t 7 := by
    rw [p', q']
    linear_combination -v'
  have e := shared_line h' ht l l'
  rw [a, b] at e
  have z : ((r-2) * (r+1)) * (levelDiff (valAt U V g) t 7 * levelDiff (valAt U V g') t 7) = 0 := by
    linear_combination -e
  have z' := (mul_eq_zero.mp z).resolve_right (mul_ne_zero n n')
  exact sub_eq_zero.mp ((mul_eq_zero.mp z').resolve_right (by intro u; apply hm; linarith only [u]))

private def halfChange (A : ℤ → ℝ) := (A 2 - 2 * A 1 + A 0) / 2
private def firstCoeff (A : ℤ → ℝ) := A 1 - A 0 - halfChange A

-- For parameter two the second difference is constant. Sum twice.
private theorem integrate {A : ℤ → ℝ}
    (E : ∀ i, 1 ≤ i → i ≤ N - 2 → stepAt A 2 i) :
    ∀ k, 0 ≤ k → k ≤ N →
      A k = A 0 + (k : ℝ) * firstCoeff A + (k : ℝ)^2 * halfChange A := by
  have B : ∀ i, 0 ≤ i → i ≤ N - 2 → bend A 2 (i+1) = 2 * halfChange A := by
    refine by_steps (K := N - 2) (fun i => bend A 2 (i+1) = 2 * halfChange A) ?_ ?_
    · norm_num [bend, halfChange] <;> ring
    · intro i a b ih
      exact (bend_next (E (i+1) (by omega) (by omega))).trans ih
  have S : ∀ i, 0 ≤ i → i ≤ N - 1 →
      A (i+1) - A i = A 1 - A 0 + 2 * (i : ℝ) * halfChange A := by
    refine by_steps (K := N - 1)
      (fun i => A (i+1) - A i = A 1 - A 0 + 2 * (i : ℝ) * halfChange A) ?_ ?_
    · simp
    · intro i a b ih
      have eq := B i a (by omega)
      unfold bend at eq
      rw [show i + 1 - 1 = i by omega] at eq
      push_cast
      linear_combination eq + ih
  refine by_steps (K := N)
    (fun k => A k = A 0 + (k : ℝ) * firstCoeff A + (k : ℝ)^2 * halfChange A) ?_ ?_
  · simp
  · intro i a b ih
    have eq := S i a (by omega)
    push_cast
    unfold firstCoeff at ih ⊢
    linear_combination eq + ih

private theorem quadratic_frame (h : NC X Y 0 N) (hN : 2 ≤ N) (E : edges X Y N 2) :
    ∃ px py ux uy wx wy : ℝ, ux * wy - uy * wx ≠ 0 ∧ ∀ k : ℤ, 0 ≤ k → k ≤ N →
      X k = px + (k : ℝ) * ux + (k : ℝ)^2 * wx ∧
      Y k = py + (k : ℝ) * uy + (k : ℝ)^2 * wy := by
  refine ⟨X 0, Y 0, firstCoeff X, firstCoeff Y, halfChange X, halfChange Y, ?_, ?_⟩
  · have nz := ncross h (k := 1) (by omega) (by omega)
    rw [show (1 : ℤ) - 1 = 0 by omega, show (1 : ℤ) + 1 = 2 by omega] at nz
    intro eq
    apply nz
    unfold firstCoeff halfChange at eq
    linear_combination 2 * eq
  · intro k a b
    exact ⟨integrate (N := N) (A := X) (fun i l u => (E i l u).1) k a b,
      integrate (N := N) (A := Y) (fun i l u => (E i l u).2) k a b⟩

private theorem even_ratio {A : ℤ → ℝ} {t : ℤ} (ht : 8 ≤ t ∧ t ≤ N - 8)
    {p u w : ℝ} (P : ∀ i, 0 ≤ i → i ≤ N → A i = p + (i : ℝ)*u + (i : ℝ)^2*w)
    (eq : A (t-2) = A (t+2)) : levelDiff A t 2 = 4 * levelDiff A t 7 := by
  rw [P (t-2) (by omega) (by omega), P (t+2) (by omega) (by omega)] at eq
  push_cast at eq
  have zero : u + 2 * (t : ℝ) * w = 0 := by linear_combination (-1/4 : ℝ) * eq
  unfold levelDiff
  rw [P (t+2) (by omega) (by omega), P (t+8) (by omega) (by omega),
    P (t+7) (by omega) (by omega)]
  push_cast
  linear_combination -2 * zero

private theorem row_parameter (h : NC X Y 0 N) (h' : NC U V 0 M)
    (hr : r ≠ 0) (E : edges U V M r) {e e' : ℤ}
    (he : 8 ≤ e ∧ e ≤ N - 8) (he' : 4 ≤ e' ∧ e' ≤ M - 4)
    (L : Cap U V X Y (strip e' e 1 2)) {px py ux uy wx wy : ℝ}
    (P : ∀ k : ℤ, 0 ≤ k → k ≤ N →
      X k = px + (k : ℝ) * ux + (k : ℝ)^2 * wx ∧
      Y k = py + (k : ℝ) * uy + (k : ℝ)^2 * wy) : r = 2 := by
  obtain ⟨g,f,m,s,l,n,a,b⟩ := read_strip h' h he' he (by omega) L
  obtain ⟨-, v, -⟩ := level_values h' hr E he' m (.inl s)
  have ratio : levelDiff (valAt X Y f) e 2 = (r+2) * levelDiff (valAt X Y f) e 7 := by
    rw [a, b]
    linear_combination -v
  have poly : ∀ i, 0 ≤ i → i ≤ N → valAt X Y f i =
      af f px py + (i : ℝ) * (f.2.1 * ux + f.2.2 * uy) +
      (i : ℝ)^2 * (f.2.1 * wx + f.2.2 * wy) := by
    intro i lo hi
    obtain ⟨x,y⟩ := P i lo hi
    simp only [valAt, af, x, y]
    ring
  have four := even_ratio he poly l
  have z : (r-2) * levelDiff (valAt X Y f) e 7 = 0 := by linear_combination four - ratio
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right n)

end

section

variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {N M : ℤ}
    {A : ZMod n → ℝ × ℝ} {B : ZMod m → ℝ × ℝ}
    {ι : ℤ → ZMod n} {ρ : ℤ → ZMod m}

private def increasing (n : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ a b, a < b → b < n → x a < x b

private theorem unique_pos (hx : increasing n x) (t s : ZMod n)
    (h : x t.val = x s.val) : t = s := by
  apply ZMod.val_injective n
  rcases lt_trichotomy t.val s.val with e | e | e
  · exact absurd h (hx _ _ e (ZMod.val_lt s)).ne
  · exact e
  · exact absurd h (hx _ _ e (ZMod.val_lt t)).ne'

private def indexes (x : ℕ → ℝ) (ι : ℤ → ZMod n) (N : ℤ) : Prop :=
  ∀ k, 0 ≤ k → k ≤ N → x (ι k).val = (k : ℝ)

private theorem restrict_poly (hn : 5 ≤ n) (h : Poly A)
    (cover : ∀ k : ℤ, 0 ≤ k → k ≤ N → ∃ t, t < n ∧ x t = k) :
    ∃ ι : ℤ → ZMod n, indexes x ι N ∧
      NC (fun k => (A (ι k)).1) (fun k => (A (ι k)).2) 0 N := by
  have selectIdx : ∀ k : ℤ, ∃ t : ZMod n, 0 ≤ k → k ≤ N → x t.val = (k : ℝ) := by
    intro k
    by_cases ok : 0 ≤ k ∧ k ≤ N
    · obtain ⟨t, ht, e⟩ := cover k ok.1 ok.2
      exact ⟨t, fun _ _ => by rw [ZMod.val_natCast_of_lt ht]; exact e⟩
    · exact ⟨0, fun l u => (ok ⟨l, u⟩).elim⟩
  choose ι hι using selectIdx
  refine ⟨ι, hι, nc_of_poly (by omega) h (ι := ι) ?_⟩
  intro k l k0 k1 l0 l1 e
  have eq := hι k k0 k1
  rw [e, hι l l0 l1] at eq
  exact_mod_cast eq.symm

-- Real grid coordinates are retained on the free side of a D or X cap.
private def rimData (x z : ℕ → ℝ) (A : ZMod n → ℝ × ℝ) (B : ZMod m → ℝ × ℝ)
    (R : List (ℝ × ℝ)) : Prop :=
  ∃ f g : Form, (∀ p ∈ R, ∃ (t : ZMod n) (s : ZMod m), x t.val = p.1 ∧
    z s.val = p.2 ∧ af f (A t).1 (A t).2 + af g (B s).1 (B s).2 = 0) ∧
    ¬ (f.2.1 = 0 ∧ f.2.2 = 0 ∧ g.2.1 = 0 ∧ g.2.2 = 0 ∧ f.1 + g.1 = 0)

private theorem transpose_rim {R : List (ℝ × ℝ)} (H : rimData x z A B R) :
    rimData z x B A (R.map Prod.swap) := by
  obtain ⟨f, g, h, nz⟩ := H
  refine ⟨g, f, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨t, s, a, b, e⟩ := h q hq
    exact ⟨s, t, b, a, by rw [add_comm]; exact e⟩
  · rintro ⟨a,b,c,d,e⟩
    exact nz ⟨c,d,a,b,by rw [add_comm]; exact e⟩

private theorem free_parallel (hm : 5 ≤ m) (hx : increasing n x) (hz : increasing m z)
    (idx : indexes x ι N) (hb : Poly B) {R : List (ℝ × ℝ)} (H : rimData x z A B R)
    {i j k l : ℤ} {t : ℝ} (hi : 0 ≤ i ∧ i ≤ N) (hj : 0 ≤ j ∧ j ≤ N)
    (hk : 0 ≤ k ∧ k ≤ N) (hl : 0 ≤ l ∧ l ≤ N)
    (p : ((i : ℝ), t+1) ∈ R) (q : ((j : ℝ), t+1) ∈ R) (s : ((i : ℝ), t-1) ∈ R)
    (u : ((k : ℝ), t) ∈ R) (v : ((l : ℝ), t) ∈ R) :
    parallelAt (fun k => (A (ι k)).1) (fun k => (A (ι k)).2) i j k l := by
  obtain ⟨f,g,h,nz⟩ := H
  let F := fun k => af f (A (ι k)).1 (A (ι k)).2
  let G := fun r => af g (B r).1 (B r).2
  have cell : ∀ a : ℤ, 0 ≤ a ∧ a ≤ N → ∀ b : ℝ, ((a : ℝ), b) ∈ R →
      ∃ r : ZMod m, z r.val = b ∧ F a + G r = 0 := by
    intro a ha b mem
    obtain ⟨w,r,ew,er,e⟩ := h ((a : ℝ),b) mem
    have eq : w = ι a := unique_pos hx w _ (ew.trans (idx a ha.1 ha.2).symm)
    rw [eq] at e
    exact ⟨r,er,e⟩
  obtain ⟨r,er,a⟩ := cell i hi _ p
  obtain ⟨r',er',b⟩ := cell j hj _ q
  obtain ⟨w,ew,c⟩ := cell i hi _ s
  obtain ⟨o,eo,d⟩ := cell k hk _ u
  obtain ⟨o',eo',e⟩ := cell l hl _ v
  rw [unique_pos hz r' r (er'.trans er.symm)] at b
  rw [unique_pos hz o' o (eo'.trans eo.symm)] at e
  refine ⟨f, ?_, show F i = F j by linarith only [a,b], show F k = F l by linarith only [d,e]⟩
  rintro ⟨fx,fy⟩
  have constF : ∀ i, F i = f.1 := by intro i; simp [F, af, fx, fy]
  rw [constF] at a c d
  simp only [G, af] at a c d
  obtain ⟨gx,gy⟩ := poly_nc (by omega) hb (p := r) (q := o) (s := w)
    (by intro eq; rw [eq] at er; linarith only [er,eo])
    (by intro eq; rw [eq] at eo; linarith only [eo,ew])
    (by intro eq; rw [eq] at er; linarith only [er,ew])
    (v := g.2.1) (w := g.2.2) (by linarith only [a,d]) (by linarith only [d,c])
  exact nz ⟨fx,fy,gx,gy,by simpa [gx,gy] using a⟩

private theorem integer_rim (hx : increasing n x) (hz : increasing m z)
    (idx : indexes x ι N) (idz : indexes z ρ M) {R : List (ℝ × ℝ)}
    (H : rimData x z A B R) {S : List (ℤ × ℤ)}
    (ok : ∀ p ∈ S, ((p.1 : ℝ), (p.2 : ℝ)) ∈ R ∧
      0 ≤ p.1 ∧ p.1 ≤ N ∧ 0 ≤ p.2 ∧ p.2 ≤ M) :
    Cap (fun k => (A (ι k)).1) (fun k => (A (ι k)).2)
      (fun k => (B (ρ k)).1) (fun k => (B (ρ k)).2) S := by
  obtain ⟨f,g,h,nz⟩ := H
  refine ⟨f,g,?_,nz⟩
  intro p hp
  obtain ⟨mem,a,b,c,d⟩ := ok p hp
  obtain ⟨t,s,et,es,e⟩ := h _ mem
  rw [unique_pos hx t (ι p.1) (et.trans (idx _ a b).symm),
      unique_pos hz s (ρ p.2) (es.trans (idz _ c d).symm)] at e
  exact e

private theorem realize_frame {W : Type} [AddCommGroup W] [Module ℝ W]
    {vs : ZMod n → W} {o : W} {α : ZMod n → Dual ℝ W}
    (hn : 5 ≤ n) (P : Pol vs o α) (hx : increasing n x) (idx : indexes x ι N)
    {px py ux uy wx wy : ℝ} (dt : ux * wy - uy * wx ≠ 0)
    (pts : ∀ k : ℤ, 0 ≤ k → k ≤ N →
      (co vs α (ι k)).1 = px + (k : ℝ) * ux + (k : ℝ)^2 * wx ∧
      (co vs α (ι k)).2 = py + (k : ℝ) * uy + (k : ℝ)^2 * wy) :
    ∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ W, Function.Injective γ ∧ Set.range γ = {f | f o = 1} ∧
      ∀ (k : ℤ) (t : ZMod n), 0 ≤ k → k ≤ N → x t.val = k →
        γ ((k : ℝ), (k : ℝ)^2) = α t := by
  obtain ⟨γ, inj, ran, vals⟩ := P.frame hn (px,py) (ux,uy) (wx,wy) dt
  refine ⟨γ,inj,ran,?_⟩
  intro k t a b eq
  rw [unique_pos hx t (ι k) (eq.trans (idx k a b).symm)]
  obtain ⟨e0,e1,e2⟩ := vals ((k : ℝ), (k : ℝ)^2)
  obtain ⟨l1,l2⟩ := pts k a b
  exact P.ext hn 0 (by rw [e0, P.one]) (by rw [e1]; exact l1.symm)
    (by rw [e2]; exact l2.symm)

end

variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}

/-- **Proposition 9.1.** Caps that force the integer points. -/
theorem prop_integer_short (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ)
    (ψ : ZMod n → ZMod m → Dual ℝ E5) (hψ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))) (C : Centre8 x z (Xq q σ) ψ o α β)
    {N M : ℤ} (hcol : ∀ k : ℤ, 0 ≤ k → k ≤ N → ∃ t, t < n ∧ x t = k) (hrow : ∀ k : ℤ, 0 ≤ k → k ≤ M → ∃ r, r < m ∧ z r = k)
    (hD : ∀ i : ℤ, 1 ≤ i → i ≤ N - 2 → ∃ j : ℝ, HasCap n m x z CC (fD i j) (cD i j))
    (hX : ∀ i : ℤ, 2 ≤ i → i ≤ N - 2 → ∃ j : ℝ, HasCap n m x z CC (fX i j) (cX i j))
    (hD' : ∀ j : ℤ, 1 ≤ j → j ≤ M - 2 → ∃ i : ℝ, HasCap n m x z CC (fD' i j) (cD' i j))
    (hX' : ∀ j : ℤ, 2 ≤ j → j ≤ M - 2 → ∃ i : ℝ, HasCap n m x z CC (fX' i j) (cX' i j))
    {c d c' e e' : ℤ} (hc4 : 4 ≤ c ∧ c ≤ N - 4) (hd4 : 4 ≤ d ∧ d ≤ N - 4) (hc8 : 8 ≤ c' ∧ c' ≤ M - 8) (he8 : 8 ≤ e ∧ e ≤ N - 8) (he4 : 4 ≤ e' ∧ e' ≤ M - 4)
    (hL1 : HasCap n m x z CC (fL1 c c') (cL1 c c')) (hL2 : HasCap n m x z CC (fL2 d c') (cL2 d c')) (hL3 : HasCap n m x z CC (fL3 e e') (cL3 e e')) :
    (∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (V8 (Xq q σ)), Function.Injective γ ∧ Set.range γ = {f | f ⟨o, C.oV⟩ = 1} ∧
      ∀ (k : ℤ) (t : ZMod n), 0 ≤ k → k ≤ N → x t.val = k → γ ((k : ℝ), (k : ℝ) ^ 2) = α t) ∧
    ∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (U8 (Xq q σ)), Function.Injective γ ∧ Set.range γ = {f | f ⟨o, C.oU⟩ = 1} ∧
      ∀ (k : ℤ) (r : ZMod m), 0 ≤ k → k ≤ M → z r.val = k → γ ((k : ℝ), (k : ℝ) ^ 2) = β r := by
  obtain ⟨P,Q⟩ := pol8 hn hm g2 g3 g4 hp q hq σ hσ ψ hψ o α β C
  have A := co_poly hn P
  have B := co_poly hm Q
  have ix : increasing n x := hx
  have iz : increasing m z := hz
  obtain ⟨ι, idx, ha⟩ := restrict_poly hn A hcol
  obtain ⟨ρ, idz, hb⟩ := restrict_poly hm B hrow
  have data : ∀ {f R}, HasCap n m x z CC f R → (∀ p ∈ R, f p.1 p.2 = 0) →
      rimData x z (co (vV q σ) α) (co (uU q σ) β) R :=
    fun {f R} h zero => cap_fun hn hm hx hz hc g2 g3 g4 hp q hq σ hσ ψ hψ o α β C h zero
  obtain ⟨r, r0, rm, Er⟩ := common_parameter ha (by omega)
    (fun i lo hi => by
      obtain ⟨j, cap⟩ := hD i lo hi
      have H := data cap (by
        intro cell mem
        simp only [cD, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [fD] <;> ring)
      exact free_parallel hm ix iz idx B H (t := j)
        (i := i) (j := i+1) (k := i-1) (l := i+2)
        (by omega) (by omega) (by omega) (by omega)
        (by simp [cD]) (by simp [cD]) (by simp [cD]) (by simp [cD]) (by simp [cD]))
    (fun i lo hi => by
      obtain ⟨j, cap⟩ := hX i lo hi
      have H := data cap (by
        intro cell mem
        simp only [cX, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [fX] <;> ring)
      exact free_parallel hm ix iz idx B H (t := j)
        (i := i-1) (j := i+1) (k := i-2) (l := i+2)
        (by omega) (by omega) (by omega) (by omega)
        (by simp [cX]) (by simp [cX]) (by simp [cX]) (by simp [cX]) (by simp [cX]))
  obtain ⟨s, s0, -, Es⟩ := common_parameter hb (by omega)
    (fun i lo hi => by
      obtain ⟨j, cap⟩ := hD' i lo hi
      have H := data cap (by
        intro cell mem
        simp only [cD', List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [fD'] <;> ring)
      exact free_parallel hn iz ix idz A (transpose_rim H) (t := j)
        (i := i) (j := i+1) (k := i-1) (l := i+2)
        (by omega) (by omega) (by omega) (by omega)
        (by simp [cD', Prod.swap]) (by simp [cD', Prod.swap]) (by simp [cD', Prod.swap]) (by simp [cD', Prod.swap]) (by simp [cD', Prod.swap]))
    (fun i lo hi => by
      obtain ⟨j, cap⟩ := hX' i lo hi
      have H := data cap (by
        intro cell mem
        simp only [cX', List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [fX'] <;> ring)
      exact free_parallel hn iz ix idz A (transpose_rim H) (t := j)
        (i := i-1) (j := i+1) (k := i-2) (l := i+2)
        (by omega) (by omega) (by omega) (by omega)
        (by simp [cX', Prod.swap]) (by simp [cX', Prod.swap]) (by simp [cX', Prod.swap]) (by simp [cX', Prod.swap]) (by simp [cX', Prod.swap]))
  have HL1 := data hL1 (by
    intro cell mem
    simp only [cL1, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [fL1] <;> ring)
  have L1 := integer_rim ix iz idx idz HL1 (S := strip c c' 1 2) (by
    intro w hw
    simp only [strip, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp [cL1], by omega, by omega, by omega, by omega⟩)
  have HL2 := data hL2 (by
    intro cell mem
    simp only [cL2, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [fL2] <;> ring)
  have L2 := integer_rim ix iz idx idz HL2 (S := strip d c' 2 4) (by
    intro w hw
    simp only [strip, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp [cL2], by omega, by omega, by omega, by omega⟩)
  have HL3 := data hL3 (by
    intro cell mem
    simp only [cL3, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [fL3] <;> ring)
  have L3 := integer_rim iz ix idz idx (transpose_rim HL3) (S := strip e' e 1 2) (by
    intro w hw
    simp only [strip, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp [cL3, Prod.swap], by omega, by omega, by omega, by omega⟩)
  have cr := column_parameter ha hb r0 rm Er hc4 hd4 hc8 L1 L2
  rw [cr] at Er
  obtain ⟨px,py,ux,uy,wx,wy,det,pts⟩ := quadratic_frame ha (by omega) Er
  refine ⟨realize_frame hn P ix idx det pts, ?_⟩
  have cs := row_parameter ha hb s0 Es he8 he4 L3 pts
  rw [cs] at Es
  obtain ⟨px',py',ux',uy',wx',wy',det',pts'⟩ := quadratic_frame hb (by omega) Es
  exact realize_frame hm Q iz idz det' pts'

end

end ShortProofs.IntegerPoints

/-! Lean checks here that this is the statement of the theorem of `Statements.lean`, word for word. -/

example : type_of% @UniquePolytopes.prop_integer := @ShortProofs.IntegerPoints.prop_integer_short
