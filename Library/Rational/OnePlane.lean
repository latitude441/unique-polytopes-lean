/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Rational.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Rational.OnePlane

Recovering the forms, first file: one coordinate plane. A point of index `x` has the two coordinates `A x`, `B x` on the two rays of the plane.

CREDIT. The integer grid, the quadratic functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler,
*Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3.
There the points of the grid are the vertices. Here, as in Section 14 of the paper, the functions are the vertices and the points of the grid are linear forms.
-/

namespace RatPU

/-- induction on nonnegative integers -/
theorem zind {P : ∀ i : ℤ, 0 ≤ i → Prop} (base : P 0 le_rfl) (succ : ∀ (k : ℤ) (hk : 0 ≤ k), P k hk → P (k + 1) (by omega))
    (i : ℤ) (h : 0 ≤ i) : P i h := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  induction n with
  | zero => exact base
  | succ n ih => exact succ n (by omega) (ih (by omega))

/-- the consecutive-line forms `h0 i + A x * h1 i + B x * h2 i`, `-1 ≤ i ≤ m`: nonnegative on the points `0..m`, zero at `i, i+1` only -/
structure Pl (m : ℤ) (A B h0 h1 h2 : ℤ → ℝ) : Prop where
  nn : ∀ i x, -1 ≤ i → i ≤ m → 0 ≤ x → x ≤ m → 0 ≤ h0 i + A x * h1 i + B x * h2 i
  z : ∀ i x, -1 ≤ i → i ≤ m → 0 ≤ x → x ≤ m → (h0 i + A x * h1 i + B x * h2 i = 0 ↔ x = i ∨ x = i + 1)
  p1 : ∀ i, -1 < i → i ≤ m → 0 < h1 i
  p2 : ∀ i, -1 ≤ i → i < m → 0 < h2 i

/-- the coordinates of a site in one plane depend only on its index there -/
theorem col_const {T : Type} (S : Set T) (pr : T → ℤ) (m : ℤ) (hm : 1 ≤ m) (box : ∀ s ∈ S, 0 ≤ pr s ∧ pr s ≤ m)
    (col : ∀ x, 0 ≤ x → x ≤ m → ∃ s ∈ S, pr s = x) (a b : T → ℝ) (h0 h1 h2 : ℤ → ℝ)
    (H : ∀ i, -1 ≤ i → i ≤ m → ∀ s ∈ S, 0 ≤ h0 i + a s * h1 i + b s * h2 i ∧
      (h0 i + a s * h1 i + b s * h2 i = 0 ↔ pr s = i ∨ pr s = i + 1))
    (H1 : ∀ i, -1 ≤ i → i ≤ m → 0 ≤ h1 i ∧ (h1 i = 0 ↔ i = -1))
    (H2 : ∀ i, -1 ≤ i → i ≤ m → 0 ≤ h2 i ∧ (h2 i = 0 ↔ i = m)) :
    ∃ A B : ℤ → ℝ, (∀ s ∈ S, a s = A (pr s) ∧ b s = B (pr s)) ∧ Pl m A B h0 h1 h2 := by
  have q1 : ∀ i, -1 < i → i ≤ m → 0 < h1 i := fun i h h' =>
    lt_of_le_of_ne (H1 i h.le h').1 fun e => by have := (H1 i h.le h').2.1 e.symm; omega
  have q2 : ∀ i, -1 ≤ i → i < m → 0 < h2 i := fun i h h' =>
    lt_of_le_of_ne (H2 i h h'.le).1 fun e => by have := (H2 i h h'.le).2.1 e.symm; omega
  have key : ∀ s ∈ S, ∀ t ∈ S, pr s = pr t → a s = a t ∧ b s = b t := by
    intro s hs t ht hst
    obtain ⟨b0, b1⟩ := box s hs
    have es1 := (H (pr s - 1) (by omega) (by omega) s hs).2.2 (Or.inr (by ring))
    have es2 := (H (pr s) (by omega) (by omega) s hs).2.2 (Or.inl rfl)
    have et1 := (H (pr s - 1) (by omega) (by omega) t ht).2.2 (Or.inr (by rw [hst]; ring))
    have et2 := (H (pr s) (by omega) (by omega) t ht).2.2 (Or.inl hst.symm)
    have p2 := q2 (pr s - 1) (by omega) (by omega)
    have p1 := q1 (pr s) (by omega) (by omega)
    have D : h1 (pr s - 1) * h2 (pr s) - h2 (pr s - 1) * h1 (pr s) ≠ 0 := by
      intro D
      rcases eq_or_lt_of_le b0 with h | h
      · have : h1 (pr s - 1) = 0 := (H1 _ (by omega) (by omega)).2.2 (by omega)
        rw [this] at D
        have := mul_pos p2 p1
        linarith
      · obtain ⟨u, hu, hpu⟩ := col (pr s - 1) (by omega) (by omega)
        have eu1 := (H (pr s - 1) (by omega) (by omega) u hu).2.2 (Or.inl hpu)
        have eu2 := H (pr s) (by omega) (by omega) u hu
        have ne : h0 (pr s) + a u * h1 (pr s) + b u * h2 (pr s) ≠ 0 := fun e => by
          have := eu2.2.1 e; omega
        have : h2 (pr s - 1) * (h0 (pr s) + a u * h1 (pr s) + b u * h2 (pr s)) = 0 := by
          linear_combination h2 (pr s) * eu1 + h2 (pr s - 1) * es2 - h2 (pr s) * es1 + (a s - a u) * D
        rcases mul_eq_zero.1 this with h | h
        · exact p2.ne' h
        · exact ne h
    constructor
    · have : (a s - a t) * (h1 (pr s - 1) * h2 (pr s) - h2 (pr s - 1) * h1 (pr s)) = 0 := by
        linear_combination h2 (pr s) * (es1 - et1) - h2 (pr s - 1) * (es2 - et2)
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h D
    · have : (b s - b t) * (h1 (pr s - 1) * h2 (pr s) - h2 (pr s - 1) * h1 (pr s)) = 0 := by
        linear_combination h1 (pr s - 1) * (es2 - et2) - h1 (pr s) * (es1 - et1)
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h D
  have col' : ∀ x, ∃ s, 0 ≤ x → x ≤ m → s ∈ S ∧ pr s = x := by
    intro x
    by_cases h : 0 ≤ x ∧ x ≤ m
    · obtain ⟨s, hs, e⟩ := col x h.1 h.2
      exact ⟨s, fun _ _ => ⟨hs, e⟩⟩
    · obtain ⟨s, -, -⟩ := col 0 le_rfl (by omega)
      exact ⟨s, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose w hw using col'
  refine ⟨fun x => a (w x), fun x => b (w x), ?_, ?_, ?_, q1, q2⟩
  · intro s hs
    obtain ⟨h1, h2⟩ := box s hs
    exact key s hs _ (hw _ h1 h2).1 (hw _ h1 h2).2.symm
  · intro i x h1 h2 h3 h4
    exact (H i h1 h2 _ (hw x h3 h4).1).1
  · intro i x h1 h2 h3 h4
    have := (H i h1 h2 _ (hw x h3 h4).1).2
    rwa [(hw x h3 h4).2] at this

/-- consecutive steps are independent -/
theorem Pl.ind {m : ℤ} {A B h0 h1 h2 : ℤ → ℝ} (P : Pl m A B h0 h1 h2) (i : ℤ) (hi : 0 ≤ i) (hi' : i + 2 ≤ m) (c d : ℝ)
    (ea : c * (A (i + 1) - A i) + d * (A (i + 2) - A (i + 1)) = 0)
    (eb : c * (B (i + 1) - B i) + d * (B (i + 2) - B (i + 1)) = 0) : c = 0 ∧ d = 0 := by
  have z0 := (P.z i i (by omega) (by omega) hi (by omega)).2 (Or.inl rfl)
  have z1 := (P.z i (i + 1) (by omega) (by omega) (by omega) (by omega)).2 (Or.inr rfl)
  have z2 : h0 i + A (i + 2) * h1 i + B (i + 2) * h2 i ≠ 0 := fun e => by
    have := (P.z i (i + 2) (by omega) (by omega) (by omega) (by omega)).1 e; omega
  have y0 : h0 (i + 1) + A i * h1 (i + 1) + B i * h2 (i + 1) ≠ 0 := fun e => by
    have := (P.z (i + 1) i (by omega) (by omega) (by omega) (by omega)).1 e; omega
  have y1 := (P.z (i + 1) (i + 1) (by omega) (by omega) (by omega) (by omega)).2 (Or.inl rfl)
  have y2 := (P.z (i + 1) (i + 2) (by omega) (by omega) (by omega) (by omega)).2 (Or.inr (by ring))
  constructor
  · have : c * (h0 (i + 1) + A i * h1 (i + 1) + B i * h2 (i + 1)) = 0 := by
      linear_combination (c - d) * y1 + d * y2 - h1 (i + 1) * ea - h2 (i + 1) * eb
    exact (mul_eq_zero.1 this).resolve_right y0
  · have : d * (h0 i + A (i + 2) * h1 i + B (i + 2) * h2 i) = 0 := by
      linear_combination (d - c) * z1 + c * z0 + h1 i * ea + h2 i * eb
    exact (mul_eq_zero.1 this).resolve_right z2

/-- two vectors on one line through 0 -/
theorem par_line {p q xa xb wa wb : ℝ} (hp : 0 < p) (h1 : xa * p + xb * q = 0) (h2 : wa * p + wb * q = 0)
    (h : ¬ (xa = 0 ∧ xb = 0)) : ∃ c, wa = c * xa ∧ wb = c * xb := by
  have hb : xb ≠ 0 := by
    intro e
    rw [e, zero_mul, add_zero] at h1
    exact h ⟨(mul_eq_zero.1 h1).resolve_right hp.ne', e⟩
  refine ⟨wb / xb, ?_, by field_simp⟩
  have : p * (wa * xb - wb * xa) = 0 := by linear_combination xb * h2 - wb * h1
  have := (mul_eq_zero.1 this).resolve_left hp.ne'
  field_simp
  linarith

/-- the first and the second chord pattern, with base index `i` -/
def Par1 (m : ℤ) (A B : ℤ → ℝ) : Prop := ∀ i, 0 ≤ i → i + 3 ≤ m → ∃ p q : ℝ, 0 < p ∧
  A (i + 1) * p + B (i + 1) * q = A (i + 2) * p + B (i + 2) * q ∧ A i * p + B i * q = A (i + 3) * p + B (i + 3) * q
def Par2 (m : ℤ) (A B : ℤ → ℝ) : Prop := ∀ i, 0 ≤ i → i + 4 ≤ m → ∃ p q : ℝ, 0 < p ∧
  A (i + 1) * p + B (i + 1) * q = A (i + 3) * p + B (i + 3) * q ∧ A i * p + B i * q = A (i + 4) * p + B (i + 4) * q

/-- the recurrence with constant `l` -/
def Rec (m : ℤ) (l : ℝ) (A : ℤ → ℝ) : Prop := ∀ i, 0 ≤ i → i + 3 ≤ m →
  (A (i + 1) - A i) + (A (i + 3) - A (i + 2)) = l * (A (i + 2) - A (i + 1))

/-- the parallels give one constant, larger than -1 -/
theorem chain {m : ℤ} (hm : 3 ≤ m) {A B h0 h1 h2 : ℤ → ℝ} (P : Pl m A B h0 h1 h2) (r1 : Par1 m A B) (r2 : Par2 m A B) :
    ∃ l : ℝ, -1 < l ∧ Rec m l A ∧ Rec m l B := by
  have s1 : ∀ i, ∃ l : ℝ, 0 ≤ i → i + 3 ≤ m →
      (A (i + 1) - A i) + (A (i + 3) - A (i + 2)) = l * (A (i + 2) - A (i + 1)) ∧
      (B (i + 1) - B i) + (B (i + 3) - B (i + 2)) = l * (B (i + 2) - B (i + 1)) := by
    intro i
    by_cases h : 0 ≤ i ∧ i + 3 ≤ m
    · obtain ⟨p, q, hp, e1, e2⟩ := r1 i h.1 h.2
      obtain ⟨c, c1, c2⟩ := par_line (p := p) (q := q) (xa := A (i + 2) - A (i + 1)) (xb := B (i + 2) - B (i + 1))
        (wa := A (i + 3) - A i) (wb := B (i + 3) - B i) hp (by linarith) (by linarith) (fun ⟨u, v⟩ => by
          have := (P.ind i h.1 (by omega) 0 1 (by rw [u]; ring) (by rw [v]; ring)).2
          exact one_ne_zero this)
      exact ⟨c - 1, fun _ _ => ⟨by linarith, by linarith⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose l hl using s1
  have s2 : ∀ i, 0 ≤ i → i + 4 ≤ m → l (i + 1) = l i := by
    intro i h h'
    obtain ⟨p, q, hp, e1, e2⟩ := r2 i h h'
    obtain ⟨a1, b1⟩ := hl i h (by omega)
    obtain ⟨a2, b2⟩ := hl (i + 1) (by omega) (by omega)
    have I := P.ind (i + 1) (by omega) (by omega)
    simp only [add_assoc, Int.reduceAdd] at a2 b2 I
    obtain ⟨c, c1, c2⟩ := par_line (p := p) (q := q) (xa := A (i + 3) - A (i + 1)) (xb := B (i + 3) - B (i + 1))
      (wa := A (i + 4) - A i) (wb := B (i + 4) - B i) hp (by linarith) (by linarith) (fun ⟨u, v⟩ => by
        have := (I 1 1 (by linarith) (by linarith)).2
        exact one_ne_zero this)
    obtain ⟨g1, g2⟩ := I (l i - c) (l (i + 1) - c) (by linear_combination c1 - a1 - a2) (by linear_combination c2 - b1 - b2)
    linarith
  have s3 : ∀ i, 0 ≤ i → i + 3 ≤ m → l i = l 0 := by
    intro i h
    induction i, h using zind with
    | base => intro _; rfl
    | succ k hk ih => intro h; rw [s2 k hk (by omega), ih (by omega)]
  refine ⟨l 0, ?_, fun i h h' => by rw [← s3 i h h']; exact (hl i h h').1, fun i h h' => by rw [← s3 i h h']; exact (hl i h h').2⟩
  obtain ⟨a1, b1⟩ := hl 0 le_rfl (by omega)
  simp only [zero_add] at a1 b1
  have z0 := (P.z 0 0 (by omega) (by omega) (by omega) (by omega)).2 (Or.inl rfl)
  have z1 := (P.z 0 1 (by omega) (by omega) (by omega) (by omega)).2 (Or.inr rfl)
  have z2 := lt_of_le_of_ne (P.nn 0 2 (by omega) (by omega) (by omega) (by omega)) (fun e => by
    have := (P.z 0 2 (by omega) (by omega) (by omega) (by omega)).1 e.symm; omega)
  have z3 := lt_of_le_of_ne (P.nn 0 3 (by omega) (by omega) (by omega) (by omega)) (fun e => by
    have := (P.z 0 3 (by omega) (by omega) (by omega) (by omega)).1 e.symm; omega)
  have : h0 0 + A 3 * h1 0 + B 3 * h2 0 = (l 0 + 1) * (h0 0 + A 2 * h1 0 + B 2 * h2 0) := by
    linear_combination h1 0 * a1 + h2 0 * b1 - (l 0 + 1) * z1 + z0
  rw [this] at z3
  have := (pos_iff_pos_of_mul_pos z3).2 z2
  linarith

/-- the contacts of a special form: indices `x0..x3` here, the values `D5, D5, D4, D0` of one ray coordinate in the other plane -/
def Con (A B : ℤ → ℝ) (x0 x1 x2 x3 : ℤ) (D5 D4 D0 : ℝ) : Prop := ∃ c p q v : ℝ, 0 < p ∧ 0 < v ∧
  c + (A x0 * p + B x0 * q) + D5 * v = 0 ∧ c + (A x1 * p + B x1 * q) + D5 * v = 0 ∧
  c + (A x2 * p + B x2 * q) + D4 * v = 0 ∧ c + (A x3 * p + B x3 * q) + D0 * v = 0

/-- the constant is 2 -/
theorem two {m j t : ℤ} (hj : 0 ≤ j) (hj' : j + 3 ≤ m) (ht : 0 ≤ t) (ht' : t + 6 = m) {A B h0 h1 h2 : ℤ → ℝ}
    (P : Pl m A B h0 h1 h2) {l : ℝ} (hl : -1 < l) (ra : Rec m l A) (rb : Rec m l B) {D5 D4 D0 : ℝ}
    (c1 : Con A B j (j + 1) (j + 2) (j + 3) D5 D4 D0) (c2 : Con A B (t + 6) (t + 4) (t + 2) t D5 D4 D0) : l = 2 := by
  obtain ⟨c, p, q, v, hp, hv, e0, e1, e2, e3⟩ := c1
  obtain ⟨c', p', q', v', hp', hv', f0, f1, f2, f3⟩ := c2
  have hh : D5 - D4 ≠ 0 := by
    intro h
    obtain ⟨g, g1, g2⟩ := par_line (p := p) (q := q) (xa := A (j + 1) - A j) (xb := B (j + 1) - B j)
      (wa := A (j + 2) - A (j + 1)) (wb := B (j + 2) - B (j + 1)) hp (by linarith)
      (by linear_combination e2 - e1 + v * h) (fun ⟨u, w⟩ => by
        have := (P.ind j hj (by omega) 1 0 (by rw [u]; ring) (by rw [w]; ring)).1
        exact one_ne_zero this)
    have := (P.ind j hj (by omega) (-g) 1 (by rw [g1]; ring) (by rw [g2]; ring)).2
    exact one_ne_zero this
  have k1 : D5 - D0 = (1 + l) * (D5 - D4) := by
    have : v * (D5 - D0 - (1 + l) * (D5 - D4)) = 0 := by
      linear_combination p * ra j hj hj' + q * rb j hj hj' - e3 + e0 + (1 + l) * e2 - (l + 1) * e1
    have := (mul_eq_zero.1 this).resolve_left hv.ne'
    linarith
  have R : ∀ i, 0 ≤ i → i + 3 ≤ m → ((A (i + 1) * p' + B (i + 1) * q') - (A i * p' + B i * q')) +
      ((A (i + 3) * p' + B (i + 3) * q') - (A (i + 2) * p' + B (i + 2) * q')) =
      l * ((A (i + 2) * p' + B (i + 2) * q') - (A (i + 1) * p' + B (i + 1) * q')) := fun i h h' => by
    linear_combination p' * ra i h h' + q' * rb i h h'
  have R0 := R t ht (by omega)
  have R1 := R (t + 1) (by omega) (by omega)
  have R2 := R (t + 2) (by omega) (by omega)
  have R3 := R (t + 3) (by omega) (by omega)
  simp only [add_assoc, Int.reduceAdd] at R1 R2 R3
  have k2 : (D5 - D0) - (D5 - D4) = (l ^ 2 - 2) * (D5 - D4) := by
    generalize A t * p' + B t * q' = y0 at *
    generalize A (t + 1) * p' + B (t + 1) * q' = y1 at *
    generalize A (t + 2) * p' + B (t + 2) * q' = y2 at *
    generalize A (t + 3) * p' + B (t + 3) * q' = y3 at *
    generalize A (t + 4) * p' + B (t + 4) * q' = y4 at *
    generalize A (t + 5) * p' + B (t + 5) * q' = y5 at *
    generalize A (t + 6) * p' + B (t + 6) * q' = y6 at *
    have S : (y2 - y0) + (y6 - y4) = (l ^ 2 - 2) * (y4 - y2) := by
      linear_combination R0 + R2 + l * R1 + R1 + R3 + l * R2
    have : v' * ((D5 - D0) - (D5 - D4) - (l ^ 2 - 2) * (D5 - D4)) = 0 := by
      linear_combination f2 - f3 - (l ^ 2 - 2) * (f1 - f2) - S + f0 - f1
    have := (mul_eq_zero.1 this).resolve_left hv'.ne'
    linarith
  have : (l - 2) * ((l + 1) * (D5 - D4)) = 0 := by linear_combination k1 - k2
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h hh

/-- with constant 2 the coordinates are quadratic in the index -/
theorem quad {m : ℤ} {A : ℤ → ℝ} (r : Rec m 2 A) : ∃ a0 a1 a2 : ℝ, ∀ x, 0 ≤ x → x ≤ m → A x = a0 + x * a1 + (x : ℝ) ^ 2 * a2 := by
  refine ⟨A 0, A 1 - A 0 - (A 2 - 2 * A 1 + A 0) / 2, (A 2 - 2 * A 1 + A 0) / 2, ?_⟩
  set a2 := (A 2 - 2 * A 1 + A 0) / 2 with h2
  set a1 := A 1 - A 0 - a2 with h1
  have key : ∀ x, 0 ≤ x → x + 2 ≤ m → A x = A 0 + x * a1 + (x : ℝ) ^ 2 * a2 ∧
      A (x + 1) = A 0 + (x + 1) * a1 + ((x : ℝ) + 1) ^ 2 * a2 ∧ A (x + 2) = A 0 + (x + 2) * a1 + ((x : ℝ) + 2) ^ 2 * a2 := by
    intro x hx
    induction x, hx using zind with
    | base => intro _; simp only [zero_add, Int.cast_zero]; refine ⟨by ring, by rw [h1]; ring, by rw [h1, h2]; ring⟩
    | succ k hk ih =>
      intro h
      obtain ⟨i0, i1, i2⟩ := ih (by omega)
      have := r k hk (by omega)
      push_cast
      simp only [add_assoc, Int.reduceAdd]
      refine ⟨by rw [i1]; ring, by rw [i2]; ring, ?_⟩
      linear_combination this + 3 * i2 - 3 * i1 + i0
  intro x h0 hm
  by_cases h : x + 2 ≤ m
  · exact (key x h0 h).1
  by_cases h' : 2 ≤ x
  · have := (key (x - 2) (by omega) (by omega)).2.2
    rw [sub_add_cancel] at this
    rw [this]; push_cast; ring
  · by_cases h'' : x = 0
    · subst h''; simp
    · have : x = 1 := by omega
      subst this; push_cast; rw [h1]; ring

end RatPU
