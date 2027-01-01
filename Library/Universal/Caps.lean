/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.Fam

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
ONE HOST FOR ALL SYSTEMS OF CHORD CAPS AND SQUARE CAPS, IN CODES. A finite family of chord caps, given by four column codes each, and of square caps, given by an integer e each, with centre rows 20 apart. For all column lists fr that satisfy the sums of the chord caps and the bounds of the square caps the capped sum is a weak system `Sys0`, and the signs of all caps at all cells are read from codes that do not depend on fr.
Chord cap with the codes o1 < o3 < o4 < o2: values with x1 + x2 = x3 + x4 and 2(x4 - x3) <= x2 - x1; in the centre row it is < 0 exactly between x1 and x2, in the two next rows between x3 and x4, else > 0; all this is read from the order of the codes. Square cap at e: F = s (s - q) + k (z^2 - 25), s = x - e, z = row - T, columns s = 2 + u, s = -2 + m, s = q = 14 + w with m = 2/3 - u, q = (3/2)((2+u)^2 + (-2+m)^2), k = (2+u)(q-2-u)/24. Then (0,+-5), (q,+-5), (2+u,+-7), (-2+m,+-1) are the rim cells. If |u - 1/2| < 1/1000 and |w - 5/12| < 14/1000, then 29.7 < 24k < 29.9, and for each integer s from -1 to 16 the number of hole rows is the one in the table `bt`; for s <= -2 and s >= 17 F is > 0. No other column is between e-3 and e+17.

Notes on the statements. `Dat` is the combinatorial pattern (no real numbers), `Dat.Ok` its conditions, `Dat.Val` the conditions on the numbers fr p in (0,1). `sys`, `code`, `far` are the hypotheses of PT4.Cls.grid_of and same_of. The table `bt` is one explicit block, the same for each square step of each system.

=== STATEMENTS
* Dat, Ok, Val, bt, sq_int, sys, code, far : Words. The capped free sum of two polygons: the columns are the sides of a convex polygon whose vertices are the points (x, x^2) for the numbers x of a finite list; the rows are the sides of a second polygon, over integers; a cap is one more point, given by an elliptic function F(x,z) = la x^2 + mu z^2 + (linear terms); a cell (x, z) is a hole of the cap if F(x,z) < 0 and a rim cell if F(x,z) = 0; a valid cell is no hole of any cap. A weak system is such data with the conditions that make the sum a polytope; nothing is asked on rigidity. One pattern for all systems of chord caps and square caps. `Dat` is a finite pattern without real numbers: chord caps, each with four columns o1 < o3 < o4 < o2, and square caps, each with an integer e; the caps have centre rows 20 apart.
* rim_p : The two rim identities of the columns 2 + u and -2 + m
* rowH : The rows of the hole cells and the rim cells
* rw' : a row near the centre is a row of the box
-/

/-! # Universal: caps

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith PT4.Cls

namespace PT4.Gf

/-! ## 1. The pattern -/
/-- the pattern of a system: places S, chord caps with four codes, square caps with an integer, rows -/
structure Dat (Q R : Type) where
  N1 : ℕ
  B : ℕ
  S : Finset ℕ
  o1 : Q → ℤ
  o2 : Q → ℤ
  o3 : Q → ℤ
  o4 : Q → ℤ
  e : R → ℤ
  row : Q ⊕ R → ℕ

/-- a code of a column below N1 -/
def Cb (N1 : ℕ) (S : Finset ℕ) (y : ℤ) : Prop := (∃ m : ℕ, m ≤ N1 ∧ y = 2 * m) ∨ ∃ p ∈ S, y = 2 * (p : ℤ) + 1

structure Dat.Ok {Q R : Type} (D : Dat Q R) : Prop where
  inj : Function.Injective D.row
  low : ∀ κ, D.row κ < D.B
  slt : ∀ p ∈ D.S, p < D.N1
  sod : ∀ p ∈ D.S, p % 12 = 3 ∨ p % 12 = 7
  cd : ∀ q, Cb D.N1 D.S (D.o1 q) ∧ Cb D.N1 D.S (D.o2 q) ∧ Cb D.N1 D.S (D.o3 q) ∧ Cb D.N1 D.S (D.o4 q)
  o2l : ∀ q, D.o2 q < 2 * D.N1
  ord : ∀ q, D.o1 q < D.o3 q ∧ D.o3 q < D.o4 q ∧ D.o4 q < D.o2 q
  e3 : ∀ r, 3 ≤ D.e r ∧ D.e r + 20 ≤ D.N1
  pm : ∀ r, ∀ d : ℤ, d = -2 ∨ d = 2 ∨ d = 14 → ∃ p ∈ D.S, (p : ℤ) = D.e r + d
  sep : ∀ r, ∀ p ∈ D.S, D.e r - 3 ≤ p → (p : ℤ) ≤ D.e r + 17 → (p : ℤ) = D.e r - 2 ∨ (p : ℤ) = D.e r + 2 ∨ (p : ℤ) = D.e r + 14

/-- the numbers of the columns -/
structure Dat.Val {Q R : Type} (D : Dat Q R) (fr : ℤ → ℝ) : Prop where
  f : Fr fr
  sum : ∀ q, vl fr (D.o1 q) + vl fr (D.o2 q) = vl fr (D.o3 q) + vl fr (D.o4 q)
  wid : ∀ q, 2 * (vl fr (D.o4 q) - vl fr (D.o3 q)) ≤ vl fr (D.o2 q) - vl fr (D.o1 q)
  u : ∀ r, |fr (D.e r + 2) - 1 / 2| < 1 / 1000
  w : ∀ r, |fr (D.e r + 14) - 5 / 12| < 14 / 1000
  m : ∀ r, fr (D.e r - 2) = 2 / 3 - fr (D.e r + 2)
  q : ∀ r, 14 + fr (D.e r + 14) = 3 / 2 * ((2 + fr (D.e r + 2)) ^ 2 + (-2 + fr (D.e r - 2)) ^ 2)

/-! ## 2. The square cap -/
/-- the factor of the rows -/
noncomputable def kq (u w : ℝ) : ℝ := (2 + u) * (12 + w - u) / 24

/-- the square cap -/
noncomputable def sqc (e u w T : ℝ) : Ell := ⟨1, kq u w, (14 + w) ^ 2 / 4 + 25 * kq u w, e + (14 + w) / 2, T⟩

theorem sqc_F (e u w T x z : ℝ) : (sqc e u w T).F x z = (x - e) * (x - e - (14 + w)) + kq u w * ((z - T) ^ 2 - 25) := by
  unfold sqc Ell.F; ring

theorem kq_bd {u w : ℝ} (hu : |u - 1 / 2| < 1 / 1000) (hw : |w - 5 / 12| < 14 / 1000) : 1.2391 < kq u w ∧ kq u w < 1.2439 := by
  rw [abs_lt] at hu hw
  unfold kq
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith [hu.1, hu.2, hw.1, hw.2]
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith [hu.1, hu.2, hw.1, hw.2]

/-- the rows of the hole in the column with the code 2e + c: |z| < bt c -/
def bt (c : ℤ) : ℤ :=
  if c = -3 then 1 else if c = -2 then 4 else if c = 0 then 5 else if c = 2 then 6 else if c = 4 then 7 else if c = 5 then 7 else if c = 6 then 8 else if c = 8 then 8
  else if c = 10 then 8 else if c = 12 then 9 else if c = 14 then 9 else if c = 16 then 9 else if c = 18 then 9 else if c = 20 then 8 else if c = 22 then 8 else if c = 24 then 7
  else if c = 26 then 7 else if c = 28 then 6 else if c = 29 then 5 else if c = 30 then 5 else if c = 32 then 3 else 0

theorem bt_out {c : ℤ} (h : c < -3 ∨ 32 < c) : bt c = 0 := by
  unfold bt
  repeat rw [ite_eq_right (by omega)]

theorem bt_all (c : ℤ) : 0 ≤ bt c ∧ bt c ≤ 9 ∧ (bt c = 0 ∨ (-3 ≤ c ∧ c ≤ 32)) := by
  by_cases h : c < -3 ∨ 32 < c
  · rw [bt_out h]; omega
  · have h1 : -3 ≤ c := by omega
    have h2 : c ≤ 32 := by omega
    refine ⟨?_, ?_, Or.inr ⟨h1, h2⟩⟩ <;> interval_cases c <;> decide

/-- hole cells and rim cells of the square cap, c = code - 2e, z = row - T -/
def QH (c z : ℤ) : Prop := -bt c < z ∧ z < bt c

def QR (c z : ℤ) : Prop := (c = -3 ∧ (z = 1 ∨ z = -1)) ∨ ((c = 0 ∨ c = 29) ∧ (z = 5 ∨ z = -5)) ∨ (c = 5 ∧ (z = 7 ∨ z = -7))

section

variable {g k : ℝ} {b z : ℤ}

theorem s_rim (hk : 0 < k) (hb : 0 < b) (h : g = k * (25 - (b : ℝ) ^ 2)) : (g + k * ((z : ℝ) ^ 2 - 25) < 0 ↔ -b < z ∧ z < b) ∧ (g + k * ((z : ℝ) ^ 2 - 25) = 0 ↔ z = b ∨ z = -b) := by
  have e : g + k * ((z : ℝ) ^ 2 - 25) = k * (((z ^ 2 - b ^ 2 : ℤ)) : ℝ) := by rw [h]; push_cast; ring
  rw [e]
  constructor
  · rw [show ∀ t : ℝ, k * t < 0 ↔ t < 0 from fun t => ⟨fun q => by by_contra n; exact absurd q (not_lt.2 (mul_nonneg hk.le (not_lt.1 n))), fun q => mul_neg_of_pos_of_neg hk q⟩, Int.cast_lt_zero]
    constructor
    · intro q; constructor <;> nlinarith
    · rintro ⟨q1, q2⟩; nlinarith
  · rw [mul_eq_zero, or_iff_right hk.ne', Int.cast_eq_zero, show z ^ 2 - b ^ 2 = (z - b) * (z + b) by ring, mul_eq_zero]
    omega

theorem s_gap (hk : 0 < k) (hb : 0 ≤ b) (h1 : k * (25 - (b : ℝ) ^ 2) < g) (h2 : 0 < b → g < k * (25 - ((b : ℝ) - 1) ^ 2)) :
    (g + k * ((z : ℝ) ^ 2 - 25) < 0 ↔ -b < z ∧ z < b) ∧ (g + k * ((z : ℝ) ^ 2 - 25) = 0 ↔ False) := by
  by_cases q : -b < z ∧ z < b
  · have b0 : 0 < b := by omega
    have h3 := h2 b0
    have a : z ^ 2 ≤ (b - 1) ^ 2 := by
      have a1 : -(b - 1) ≤ z := by omega
      have a2 : z ≤ b - 1 := by omega
      nlinarith
    have a' : (z : ℝ) ^ 2 ≤ ((b : ℝ) - 1) ^ 2 := by exact_mod_cast a
    have n : g + k * ((z : ℝ) ^ 2 - 25) < 0 := by nlinarith [mul_le_mul_of_nonneg_left a' hk.le]
    exact ⟨iff_of_true n q, iff_of_false n.ne id⟩
  · have a : b ^ 2 ≤ z ^ 2 := by
      have : z ≤ -b ∨ b ≤ z := by omega
      rcases this with t | t <;> nlinarith
    have a' : (b : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := by exact_mod_cast a
    have n : 0 < g + k * ((z : ℝ) ^ 2 - 25) := by nlinarith [mul_le_mul_of_nonneg_left a' hk.le]
    exact ⟨iff_of_false n.not_gt q, iff_of_false n.ne' id⟩

end

section

variable {Q R : Type} {D : Dat Q R} {fr : ℤ → ℝ}

theorem Dat.Val.kb (V : D.Val fr) (r : R) : 1.2391 < kq (fr (D.e r + 2)) (fr (D.e r + 14)) ∧ kq (fr (D.e r + 2)) (fr (D.e r + 14)) < 1.2439 := kq_bd (V.u r) (V.w r)

/-- the signs of the square cap at an integer column -/
theorem sq_int {u w : ℝ} (hu : |u - 1 / 2| < 1 / 1000) (hw : |w - 5 / 12| < 14 / 1000) (s z : ℤ) :
    ((s : ℝ) * (s - (14 + w)) + kq u w * ((z : ℝ) ^ 2 - 25) < 0 ↔ QH (2 * s) z) ∧ ((s : ℝ) * (s - (14 + w)) + kq u w * ((z : ℝ) ^ 2 - 25) = 0 ↔ QR (2 * s) z) := by
  obtain ⟨k1, k2⟩ := kq_bd hu hw
  rw [abs_lt] at hw
  obtain ⟨w1, w2⟩ := hw
  generalize kq u w = k at *
  have k0 : 0 < k := by linarith
  by_cases h0 : s = 0
  · subst h0
    have := s_rim (g := ((0 : ℤ) : ℝ) * (((0 : ℤ) : ℝ) - (14 + w))) (k := k) (b := 5) (z := z) k0 (by norm_num) (by push_cast; ring)
    rw [this.1, this.2]
    constructor
    · unfold QH bt; norm_num
    · unfold QR; omega
  have R0 : ¬ QR (2 * s) z := by unfold QR; omega
  have key : ∀ b : ℤ, bt (2 * s) = b → 0 ≤ b → k * (25 - (b : ℝ) ^ 2) < (s : ℝ) * (s - (14 + w)) → (0 < b → (s : ℝ) * (s - (14 + w)) < k * (25 - ((b : ℝ) - 1) ^ 2)) →
      ((s : ℝ) * (s - (14 + w)) + k * ((z : ℝ) ^ 2 - 25) < 0 ↔ QH (2 * s) z) ∧ ((s : ℝ) * (s - (14 + w)) + k * ((z : ℝ) ^ 2 - 25) = 0 ↔ QR (2 * s) z) := by
    intro b hb b0 h1 h2
    have := s_gap (z := z) k0 b0 h1 h2
    rw [this.1, this.2]
    exact ⟨by unfold QH; rw [hb], iff_of_false id R0⟩
  by_cases h1 : s ≤ -2
  · have q : (s : ℝ) ≤ -2 := by exact_mod_cast h1
    refine key 0 (bt_out (by omega)) le_rfl (by push_cast; nlinarith) (fun h => absurd h (lt_irrefl _))
  by_cases h2 : 17 ≤ s
  · have q : (17 : ℝ) ≤ (s : ℝ) := by exact_mod_cast h2
    refine key 0 (bt_out (by omega)) le_rfl (by push_cast; nlinarith) (fun h => absurd h (lt_irrefl _))
  have a : -1 ≤ s := by omega
  have b : s ≤ 16 := by omega
  interval_cases s
  · exact key 4 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)
  · exact absurd rfl h0
  · exact key 6 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)
  · exact key 7 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)
  · exact key 8 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)
  · exact key 8 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)
  · exact key 8 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)
  · exact key 9 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)
  · exact key 9 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)
  · exact key 9 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)
  · exact key 9 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)
  · exact key 8 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)
  · exact key 8 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)
  · exact key 7 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)
  · exact key 7 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)
  · exact key 6 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)
  · exact key 5 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)
  · exact key 3 (by decide) (by norm_num) (by push_cast; linarith) (fun _ => by push_cast; linarith)

/-- the two rim identities of the columns 2 + u and -2 + m -/
theorem rim_p {u w m : ℝ} (hm : m = 2 / 3 - u) (hq : 14 + w = 3 / 2 * ((2 + u) ^ 2 + (-2 + m) ^ 2)) :
    (2 + u) * (2 + u - (14 + w)) = kq u w * (25 - ((7 : ℤ) : ℝ) ^ 2) ∧ (-2 + m) * (-2 + m - (14 + w)) = kq u w * (25 - ((1 : ℤ) : ℝ) ^ 2) := by
  have hw : w = 3 / 2 * ((2 + u) ^ 2 + (-2 + m) ^ 2) - 14 := by linarith
  subst hw; subst hm
  unfold kq
  constructor <;> push_cast <;> ring

/-! ## 3. All caps -/
/-- the centre row -/
def Dat.T (D : Dat Q R) (κ : Q ⊕ R) : ℤ := 10 + 20 * D.row κ

/-- the number of rows -/
def Dat.M1 (D : Dat Q R) : ℕ := 20 * D.B + 20

/-- the caps -/
noncomputable def Dat.C (D : Dat Q R) (fr : ℤ → ℝ) : Q ⊕ R → Ell
  | .inl q => chord (vl fr (D.o1 q)) (vl fr (D.o2 q)) (vl fr (D.o3 q)) (D.T (.inl q))
  | .inr r => sqc (D.e r) (fr (D.e r + 2)) (fr (D.e r + 14)) (D.T (.inr r))

/-- hole cells and rim cells in codes -/
def Dat.H (D : Dat Q R) : Q ⊕ R → ℤ → ℤ → Prop
  | .inl q => CH (D.o1 q) (D.o2 q) (D.o3 q) (D.o4 q) (D.T (.inl q))
  | .inr r => fun y z => QH (y - 2 * D.e r) (z - D.T (.inr r))

def Dat.Rm (D : Dat Q R) : Q ⊕ R → ℤ → ℤ → Prop
  | .inl q => CR (D.o1 q) (D.o2 q) (D.o3 q) (D.o4 q) (D.T (.inl q))
  | .inr r => fun y z => QR (y - 2 * D.e r) (z - D.T (.inr r))

theorem Dat.ch (O : D.Ok) (V : D.Val fr) (q : Q) : Ch (vl fr (D.o1 q)) (vl fr (D.o2 q)) (vl fr (D.o3 q)) (vl fr (D.o4 q)) :=
  have m := vl_mono V.f
  ⟨m (O.ord q).1, m (O.ord q).2.1, m (O.ord q).2.2, V.sum q, V.wid q⟩

theorem sgn_ch' (h : Fr fr) {y1 y2 y3 y4 : ℤ} (c : Ch (vl fr y1) (vl fr y2) (vl fr y3) (vl fr y4)) (y z T : ℤ) :
    ((chord (vl fr y1) (vl fr y2) (vl fr y3) T).F (vl fr y) z < 0 ↔ CH y1 y2 y3 y4 T y z) ∧ ((chord (vl fr y1) (vl fr y2) (vl fr y3) T).F (vl fr y) z = 0 ↔ CR y1 y2 y3 y4 T y z) := by
  have mo := vl_mono h
  have lt : ∀ a b : ℤ, vl fr a < vl fr b ↔ a < b := fun a b => mo.lt_iff_lt
  have eq : ∀ a b : ℤ, vl fr a = vl fr b ↔ a = b := fun a b => mo.injective.eq_iff
  unfold CH CR
  by_cases e : z = T
  · subst e
    have := ch0 (T := (z : ℝ)) (X := vl fr y) c
    rw [this.1, this.2, lt, lt, eq, eq]
    constructor <;> constructor <;> intro q <;> omega
  by_cases e1 : z = T + 1 ∨ z = T - 1
  · have hz : ((z : ℝ) - T) ^ 2 = 1 := by rcases e1 with e1 | e1 <;> rw [e1] <;> push_cast <;> ring
    have := ch1 (X := vl fr y) c hz
    rw [this.1, this.2, lt, lt, eq, eq]
    constructor <;> constructor <;> intro q <;> omega
  · have hz : (4 : ℝ) ≤ ((z : ℝ) - T) ^ 2 := by
      have : z - T ≤ -2 ∨ 2 ≤ z - T := by omega
      rcases this with q | q
      · have q' : (z : ℝ) - T ≤ -2 := by exact_mod_cast q
        nlinarith
      · have q' : (2 : ℝ) ≤ (z : ℝ) - T := by exact_mod_cast q
        nlinarith
    have p := ch_far (X := vl fr y) c hz
    exact ⟨⟨fun q => absurd q (not_lt.2 p.le), fun q => by omega⟩, ⟨fun q => absurd q p.ne', fun q => by omega⟩⟩

theorem sgn_sq (O : D.Ok) (V : D.Val fr) (r : R) {y : ℤ} (hy : Cd D.N1 D.S y) (z T : ℤ) :
    ((sqc (D.e r) (fr (D.e r + 2)) (fr (D.e r + 14)) T).F (vl fr y) z < 0 ↔ QH (y - 2 * D.e r) (z - T)) ∧
    ((sqc (D.e r) (fr (D.e r + 2)) (fr (D.e r + 14)) T).F (vl fr y) z = 0 ↔ QR (y - 2 * D.e r) (z - T)) := by
  have hu := V.u r; have hw := V.w r
  obtain ⟨k1, k2⟩ := V.kb r
  have hr := rim_p (V.m r) (V.q r)
  have cz : ((z : ℝ) - T) = ((z - T : ℤ) : ℝ) := by push_cast; ring
  rw [sqc_F, cz]
  generalize z - T = ζ
  rcases hy with ⟨m, -, rfl⟩ | ⟨p, hp, rfl⟩
  · have := sq_int hu hw ((m : ℤ) - D.e r) ζ
    rw [vl_even, show 2 * (m : ℤ) - 2 * D.e r = 2 * ((m : ℤ) - D.e r) by ring, ← this.1, ← this.2]
    push_cast
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have hf := V.f p
    rw [vl_odd]
    generalize hk : kq (fr (D.e r + 2)) (fr (D.e r + 14)) = k at *
    have k0 : 0 < k := by linarith
    have fin : ∀ {c b : ℤ} {g : ℝ}, 2 * (p : ℤ) + 1 - 2 * D.e r = c → ((p : ℤ) : ℝ) + fr p - D.e r = g → 0 < b → bt c = b → (QR c ζ ↔ ζ = b ∨ ζ = -b) → g * (g - (14 + fr (D.e r + 14))) = k * (25 - (b : ℝ) ^ 2) →
        ((((p : ℤ) : ℝ) + fr p - D.e r) * (((p : ℤ) : ℝ) + fr p - D.e r - (14 + fr (D.e r + 14))) + k * ((ζ : ℝ) ^ 2 - 25) < 0 ↔ QH (2 * (p : ℤ) + 1 - 2 * D.e r) ζ) ∧
        ((((p : ℤ) : ℝ) + fr p - D.e r) * (((p : ℤ) : ℝ) + fr p - D.e r - (14 + fr (D.e r + 14))) + k * ((ζ : ℝ) ^ 2 - 25) = 0 ↔ QR (2 * (p : ℤ) + 1 - 2 * D.e r) ζ) := by
      intro c b g h1 h2 b0 hb hR hg
      rw [h1, h2, hR]
      have := s_rim (z := ζ) k0 b0 hg
      rw [this.1, this.2]
      exact ⟨by unfold QH; rw [hb], Iff.rfl⟩
    by_cases h1 : (p : ℤ) < D.e r - 3 ∨ D.e r + 17 < p
    · -- far away
      have g0 : 25 * k < (((p : ℤ) : ℝ) + fr p - D.e r) * (((p : ℤ) : ℝ) + fr p - D.e r - (14 + fr (D.e r + 14))) := by
        rw [abs_lt] at hw
        rcases h1 with h | h
        · have : ((p : ℤ) : ℝ) ≤ D.e r - 4 := by exact_mod_cast (by omega : (p : ℤ) ≤ D.e r - 4)
          nlinarith
        · have : (D.e r : ℝ) + 18 ≤ ((p : ℤ) : ℝ) := by exact_mod_cast (by omega : D.e r + 18 ≤ (p : ℤ))
          nlinarith
      have := s_gap (g := (((p : ℤ) : ℝ) + fr p - D.e r) * (((p : ℤ) : ℝ) + fr p - D.e r - (14 + fr (D.e r + 14)))) (z := ζ) (b := 0) k0 le_rfl (by have g1 := g0; push_cast at g1 ⊢; linarith) (fun h => absurd h (lt_irrefl _))
      have hb : bt (2 * (p : ℤ) + 1 - 2 * D.e r) = 0 := bt_out (by omega)
      rw [this.1, this.2]
      refine ⟨by unfold QH; rw [hb], iff_of_false id ?_⟩
      unfold QR; omega
    · have h3 := O.sep r p hp (by omega) (by omega)
      rcases h3 with h | h | h
      · refine fin (c := -3) (b := 1) (g := -2 + fr (D.e r - 2)) (by omega) (by rw [h]; push_cast; ring) (by norm_num) (by decide) (by unfold QR; omega) hr.2
      · refine fin (c := 5) (b := 7) (g := 2 + fr (D.e r + 2)) (by omega) (by rw [h]; push_cast; ring) (by norm_num) (by decide) (by unfold QR; omega) hr.1
      · refine fin (c := 29) (b := 5) (g := 14 + fr (D.e r + 14)) (by omega) (by rw [h]; push_cast; ring) (by norm_num) (by decide) (by unfold QR; omega) (by push_cast; ring)

theorem Dat.code (O : D.Ok) (V : D.Val fr) : Code D.N1 D.S fr (D.C fr) D.H D.Rm := by
  have key : ∀ (κ : Q ⊕ R) (y : ℤ), Cd D.N1 D.S y → ∀ z : ℕ, ((D.C fr κ).F (vl fr y) z < 0 ↔ D.H κ y z) ∧ ((D.C fr κ).F (vl fr y) z = 0 ↔ D.Rm κ y z) := by
    intro κ y hy z
    rcases κ with q | r
    · have := sgn_ch' V.f (Dat.ch O V q) y z (D.T (.inl q))
      rw [Int.cast_natCast] at this; exact this
    · have := sgn_sq O V r hy z (D.T (.inr r))
      rw [Int.cast_natCast] at this; exact this
  exact ⟨fun c y hy z => (key c y hy z).1, fun c y hy z => (key c y hy z).2⟩

/-- the rows of the hole cells and the rim cells -/
theorem Dat.rowH {κ : Q ⊕ R} {y z : ℤ} (h : D.H κ y z) : D.T κ - 8 ≤ z ∧ z ≤ D.T κ + 8 := by
  rcases κ with q | r
  · have h : CH _ _ _ _ _ _ _ := h
    unfold CH at h; omega
  · have h : QH _ _ := h
    have := bt_all (y - 2 * D.e r)
    unfold QH at h; omega

theorem Dat.rowR {κ : Q ⊕ R} {y z : ℤ} (h : D.Rm κ y z) : D.T κ - 8 ≤ z ∧ z ≤ D.T κ + 8 := by
  rcases κ with q | r
  · have h : CR _ _ _ _ _ _ _ := h
    unfold CR at h; omega
  · have h : QR _ _ := h
    unfold QR at h; omega

theorem Dat.near (O : D.Ok) {κ κ' : Q ⊕ R} {z z' : ℤ} (h : D.T κ - 8 ≤ z ∧ z ≤ D.T κ + 8) (h' : D.T κ' - 8 ≤ z' ∧ z' ≤ D.T κ' + 8) (a : z ≤ z' + 1) (b : z' ≤ z + 1) : κ = κ' :=
  O.inj (by unfold Dat.T at h h'; omega)

theorem Cb.pos {N1 : ℕ} {S : Finset ℕ} {y : ℤ} (h : Cb N1 S y) : 0 ≤ y := by
  rcases h with ⟨m, -, h⟩ | ⟨p, -, h⟩ <;> omega

theorem Dat.far (O : D.Ok) : Far D.N1 D.M1 D.H where
  box := by
    intro κ y z h
    have rr := Dat.rowH h
    have l := O.low κ
    have t : 1 ≤ z ∧ z + 1 ≤ D.M1 := by unfold Dat.T at rr; unfold Dat.M1; push_cast; omega
    refine ⟨?_, ?_, t⟩ <;> rcases κ with q | r
    · have h : CH _ _ _ _ _ _ _ := h
      have := (O.cd q).1.pos; have := O.ord q
      unfold CH at h; omega
    · have h : QH _ _ := h
      have := O.e3 r
      have := bt_all (y - 2 * D.e r)
      unfold QH at h; omega
    · have h : CH _ _ _ _ _ _ _ := h
      have := O.o2l q; have := O.ord q
      unfold CH at h; omega
    · have h : QH _ _ := h
      have := O.e3 r
      have := bt_all (y - 2 * D.e r)
      unfold QH at h; omega
  sep := fun κ κ' y z y' z' h h' a b => Dat.near O (Dat.rowH h) (Dat.rowH h') a b

theorem Cb.col {N1 : ℕ} {S : Finset ℕ} {y : ℤ} (h : Cb N1 S y) (hf : Fr fr) : vl fr y ∈ Cols N1 (XS S fr) := (cols_iff _ _ hf).2 h

theorem Cb.cd {N1 : ℕ} {S : Finset ℕ} {y : ℤ} (h : Cb N1 S y) : Cd N1 S y := by
  rcases h with ⟨m, h1, h2⟩ | h
  · exact Or.inl ⟨m, by omega, h2⟩
  · exact Or.inr h

theorem Dat.cbe (O : D.Ok) (r : R) : Cb D.N1 D.S (2 * D.e r) ∧ Cb D.N1 D.S (2 * D.e r + 5) ∧ Cb D.N1 D.S (2 * D.e r + -3) ∧ Cb D.N1 D.S (2 * D.e r + 29) := by
  have := O.e3 r
  refine ⟨Or.inl ⟨(D.e r).toNat, by omega, by omega⟩, ?_, ?_, ?_⟩
  · obtain ⟨p, h1, h2⟩ := O.pm r 2 (by simp); exact Or.inr ⟨p, h1, by omega⟩
  · obtain ⟨p, h1, h2⟩ := O.pm r (-2) (by simp); exact Or.inr ⟨p, h1, by omega⟩
  · obtain ⟨p, h1, h2⟩ := O.pm r 14 (by simp); exact Or.inr ⟨p, h1, by omega⟩

/-- a row near the centre is a row of the box -/
theorem Dat.rw' (O : D.Ok) (κ : Q ⊕ R) (d : ℤ) (h : -8 ≤ d) (h' : d ≤ 8) : ∃ z : ℕ, z ≤ D.M1 ∧ (z : ℤ) = D.T κ + d ∧ (z : ℝ) = (D.T κ : ℝ) + d := by
  have l := O.low κ
  have : ((D.T κ + d).toNat : ℤ) = D.T κ + d := by unfold Dat.T; omega
  have t : (((D.T κ + d).toNat : ℤ) : ℝ) = ((D.T κ + d : ℤ) : ℝ) := by rw [this]
  push_cast at t
  exact ⟨(D.T κ + d).toNat, by unfold Dat.T Dat.M1; omega, this, t⟩

theorem Dat.sys (O : D.Ok) (V : D.Val fr) : Sys0 D.N1 D.M1 (XS D.S fr) (D.C fr) := by
  have co := Dat.code O V
  refine ⟨good_XS V.f O.slt, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (q | r)
    · have k := Dat.ch O V q
      exact ⟨div_pos one_pos k.D, one_pos, div_pos (div_pos (pow_pos (by linarith [k.a, k.b, k.c]) 2) (by norm_num)) k.D⟩
    · obtain ⟨k1, k2⟩ := V.kb r
      refine ⟨one_pos, by show 0 < kq _ _; linarith, ?_⟩
      show 0 < (14 + fr (D.e r + 14)) ^ 2 / 4 + 25 * kq _ _
      nlinarith [sq_nonneg (14 + fr (D.e r + 14))]
  · rintro (q | r) x z hxz
    · have k := Dat.ch O V q
      show 0 < (chord _ _ _ _).F x z
      rcases hxz with h | h
      · refine ch_right k (lt_of_lt_of_le ?_ h)
        have := vl_mono V.f (O.o2l q)
        rw [vl_even] at this; simpa using this
      · refine ch_far k ?_
        have l := O.low (.inl q)
        have : (D.T (.inl q) + 2 : ℤ) ≤ ((D.M1 : ℕ) : ℤ) := by unfold Dat.T Dat.M1; push_cast; omega
        have : ((D.T (.inl q) + 2 : ℤ) : ℝ) ≤ ((D.M1 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this
        nlinarith
    · obtain ⟨k1, k2⟩ := V.kb r
      have hw := V.w r
      rw [abs_lt] at hw
      show 0 < (sqc _ _ _ _).F x z
      rw [sqc_F]
      generalize kq _ _ = k at *
      rcases hxz with h | h
      · have : (D.e r + 20 : ℝ) ≤ (D.N1 : ℝ) := by exact_mod_cast (O.e3 r).2
        have a : 25 * k < (x - D.e r) * (x - D.e r - (14 + fr (D.e r + 14))) := by nlinarith
        nlinarith [mul_nonneg (by linarith : 0 ≤ k) (sq_nonneg (z - D.T (.inr r)))]
      · have l := O.low (.inr r)
        have : (D.T (.inr r) + 10 : ℤ) ≤ ((D.M1 : ℕ) : ℤ) := by unfold Dat.T Dat.M1; push_cast; omega
        have : ((D.T (.inr r) + 10 : ℤ) : ℝ) ≤ ((D.M1 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this
        have a : 100 ≤ (z - D.T (.inr r)) ^ 2 := by nlinarith
        have b : k * 100 ≤ k * (z - D.T (.inr r)) ^ 2 := mul_le_mul_of_nonneg_left a (by linarith)
        nlinarith [sq_nonneg (2 * (x - D.e r) - (14 + fr (D.e r + 14)))]
  · rintro (q | r)
    · have k := Dat.ch O V q
      obtain ⟨z, hz, -, e⟩ := Dat.rw' O (.inl q) 0 (by norm_num) (by norm_num)
      refine ⟨_, (O.cd q).2.2.1.col V.f, z, hz, ?_⟩
      rw [e]; push_cast; rw [add_zero]
      exact (ch0 k).1.2 ⟨k.a, by linarith [k.b, k.c]⟩
    · obtain ⟨z, hz, e, -⟩ := Dat.rw' O (.inr r) 0 (by norm_num) (by norm_num)
      refine ⟨_, (Dat.cbe O r).1.col V.f, z, hz, ?_⟩
      refine (co.neg (.inr r) _ (Dat.cbe O r).1.cd z).2 ?_
      show QH _ _
      rw [e]; unfold QH
      rw [show 2 * D.e r - 2 * D.e r = 0 by ring, show D.T (.inr r) + 0 - D.T (.inr r) = 0 by ring]; decide
  · intro c c' ne x hx z hz hh
    by_contra q
    have e := cols_code _ V.f hx
    have cd : Cd D.N1 D.S (xi x) := by
      rw [e] at hx; exact Cb.cd ((cols_iff _ _ V.f).1 hx)
    rw [e] at hh q
    have r1 := Dat.rowH ((co.neg c _ cd z).1 hh)
    have r2 : D.T c' - 8 ≤ (z : ℤ) ∧ (z : ℤ) ≤ D.T c' + 8 := by
      rcases lt_or_eq_of_le (not_lt.1 q) with q | q
      · exact Dat.rowH ((co.neg c' _ cd z).1 q)
      · exact Dat.rowR ((co.zero c' _ cd z).1 q)
    exact ne (Dat.near O r1 r2 (by omega) (by omega))
  · rintro (q | r) e he
    · have k := Dat.ch O V q
      obtain ⟨z0, h0, -, e0⟩ := Dat.rw' O (.inl q) 0 (by norm_num) (by norm_num)
      obtain ⟨z1, h1, -, e1⟩ := Dat.rw' O (.inl q) 1 (by norm_num) (by norm_num)
      obtain ⟨z2, h2, -, e2⟩ := Dat.rw' O (.inl q) (-1) (by norm_num) (by norm_num)
      push_cast at e0 e1 e2
      rw [add_zero] at e0
      rw [← sub_eq_add_neg] at e2
      have F0 : ∀ x, x ∈ Cols D.N1 (XS D.S fr) → x = vl fr (D.o1 q) ∨ x = vl fr (D.o2 q) → e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * (D.T (.inl q)) + e 4 * (D.T (.inl q) : ℝ) ^ 2 = 0 := by
        intro x hx h
        have := he x hx z0 h0 (by rw [e0]; exact (ch0 k).2.2 h)
        rwa [e0] at this
      have p1 := he _ ((O.cd q).2.2.1.col V.f) z1 h1 (by rw [e1]; exact (ch1 k (by ring)).2.2 (Or.inl rfl))
      have p2 := he _ ((O.cd q).2.2.1.col V.f) z2 h2 (by rw [e2]; exact (ch1 k (by ring)).2.2 (Or.inl rfl))
      rw [e1] at p1; rw [e2] at p2
      exact ch_I3 k e (F0 _ ((O.cd q).1.col V.f) (Or.inl rfl)) (F0 _ ((O.cd q).2.1.col V.f) (Or.inr rfl)) p1 p2
    · obtain ⟨c0, c1, c2, c3⟩ := Dat.cbe O r
      have P : ∀ (y d : ℤ), Cb D.N1 D.S y → -8 ≤ d → d ≤ 8 → QR (y - 2 * D.e r) d →
          e 0 + e 1 * vl fr y + e 2 * vl fr y ^ 2 + e 3 * ((D.T (.inr r) : ℝ) + d) + e 4 * ((D.T (.inr r) : ℝ) + d) ^ 2 = 0 := by
        intro y d hy h1 h2 hq
        obtain ⟨z, hz, e1, e2⟩ := Dat.rw' O (.inr r) d h1 h2
        have := he _ (hy.col V.f) z hz ((co.zero (.inr r) _ hy.cd z).2 (by
          show QR _ _
          rw [e1, show D.T (.inr r) + d - D.T (.inr r) = d by ring]; exact hq))
        rwa [e2] at this
      have a1 := P _ 5 c0 (by norm_num) (by norm_num) (by unfold QR; omega)
      have a2 := P _ (-5) c0 (by norm_num) (by norm_num) (by unfold QR; omega)
      have a3 := P _ 5 c3 (by norm_num) (by norm_num) (by unfold QR; omega)
      have a4 := P _ 7 c1 (by norm_num) (by norm_num) (by unfold QR; omega)
      have v1 : vl fr (2 * D.e r + 5) = D.e r + 2 + fr (D.e r + 2) := by rw [show 2 * D.e r + 5 = 2 * (D.e r + 2) + 1 by ring, vl_odd]; push_cast; ring
      have v3 : vl fr (2 * D.e r + 29) = D.e r + 14 + fr (D.e r + 14) := by rw [show 2 * D.e r + 29 = 2 * (D.e r + 14) + 1 by ring, vl_odd]; push_cast; ring
      rw [vl_even] at a1 a2
      rw [v3] at a3
      rw [v1] at a4
      have h1 := (rim_p (V.m r) (V.q r)).1
      have hq0 : 14 + fr (D.e r + 14) ≠ 0 := by have := V.f (D.e r + 14); linarith
      show ∃ k : ℝ, ∀ x z : ℝ, _ = k * (sqc _ _ _ _).F x z
      simp only [sqc_F]
      generalize kq _ _ = k at *
      generalize (D.e r : ℝ) = E at *
      generalize (D.T (.inr r) : ℝ) = T at *
      generalize fr (D.e r + 2) = u at *
      generalize fr (D.e r + 14) = w at *
      push_cast at a1 a2 a3 a4 h1
      have b3 : e 3 = -(2 * T) * e 4 := by linear_combination (a1 - a2) / 10
      have b1 : e 1 = -(e 2) * (2 * E + (14 + w)) := by
        have : (14 + w) * (e 1 + e 2 * (2 * E + (14 + w))) = 0 := by linear_combination a3 - a1
        linear_combination (mul_eq_zero.1 this).resolve_left hq0
      have b4 : e 4 = k * e 2 := by
        rw [b1, b3] at a1 a4
        linear_combination (a4 - a1) / 24 - e 2 / 24 * h1
      refine ⟨e 2, fun x z => ?_⟩
      rw [b4] at b3 a1 ⊢
      rw [b1, b3] at a1 ⊢
      linear_combination a1

end

end PT4.Gf
