/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.Cone
public import Library.NumberFields.Down

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE LATTICE LEMMA. Two grids with the same numbers of columns and rows and with caps that have the same signs at all cells have the same zero sets of non-negative forms, if in each of them no hole cell of one cap is a neighbour (same row or same column, next number) of a hole cell of another cap.
A form >= 0 on all vectors, not 0, is a positive multiple of T(p,q) with p in the polygon A, q in the polygon B and all caps >= 0 at (p,q) (`norm_form`). By `cone_ind` it is enough to treat the forms whose zeros span a hyperplane.
(a) Two caps are never both negative at one point of A x B: the value of a cap is at least a mean of its values at the four corners of the grid rectangle of (p1,q1) (`cap_mean`), so both caps have a hole cell in this rectangle, and by `nb` these are opposite corners. The mean is affine in the two coordinates (alpha,beta) of the rectangle, because W00 + W11 = W10 + W01; so one cap is negative only for alpha + beta < 1 and the other only for alpha + beta > 1 (`diag`).
(b) If p is inside A, or q inside B, or p and q both inside sides, there are two free directions; by (a) and `two_dir` one of them keeps all zeros, so the zeros do not span a hyperplane.
(c) So p, q are vertices (a cell), or one of them is a vertex and the other is inside a side. Then some cap is zero there and changes along the side. The closing sides have no hole at their ends, so the side is a grid edge with a hole cell of the cap at one end and a positive value at the other end.
(d) At such a point all other caps are positive, because they are positive at the hole cell and >= 0 at the other end. So the zero set is read from the signs at the cells, and the other grid has a point with the same zero set: the cell with the same numbers, or the zero of the same cap on the same grid edge.

Notes on the statements. `gvec` is `vec` for any numbers n, m >= 3 of increasing columns f and rows g and any finite family of caps. Nothing is assumed on rims or on rigidity.

=== STATEMENTS
* lattice : Let two grids have the same numbers of columns and rows, and caps with the same signs at all cells. Let in each of them no hole cell of one cap be equal to or a neighbour of a hole cell of another cap, and let no hole meet the first or last row or column (`Grid`). Then for each linear form >= 0 on the vectors of the first grid there is one of the second with the same zero set.
* diag : Two holes at opposite corners of a grid rectangle: the two negative regions are on two sides of the diagonal
* dirs : Two directions that stay in A x B: one of them keeps all caps that are zero
* side : a side that is zero inside a segment is zero along it
* segA : Inside a side of A some cap is zero and not constant
* extreme : THE EXTREME FORMS: open cells and zeros of a cap on a grid edge
* side_same : a cell has the same sides in both grids
* edge : The zero of a cap on a grid edge has a partner in the other grid
-/

/-! # Classes: lattice

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith

namespace PT4.Cls

/-- the vectors of the sides of A, the sides of B and the caps -/
noncomputable def gvec {κ : Type} (n m : ℕ) (f g : ℕ → ℝ) (E : κ → Ell) : ZMod n ⊕ ZMod m ⊕ κ → Fin 5 → ℝ
  | .inl t => ![side n f t.val 0, side n f t.val 1, side n f t.val 2, 0, 0]
  | .inr (.inl r) => ![side m g r.val 0, 0, 0, side m g r.val 1, side m g r.val 2]
  | .inr (.inr c) => (E c).vec

/-- A GRID WITH CAPS: increasing columns and rows; a hole cell of one cap is in no hole and no rim of another cap (`nb0`); hole cells of two caps are not neighbours in a row or column (`nb`); no hole in the first and the last column and row -/
structure Grid {κ : Type} (n m : ℕ) (f g : ℕ → ℝ) (E : κ → Ell) : Prop where
  hn : 3 ≤ n
  hm : 3 ≤ m
  hf : Inc1 n f
  hg : Inc1 m g
  pos : ∀ c, 0 < (E c).la ∧ 0 < (E c).mu
  nb0 : ∀ c c', c ≠ c' → ∀ t r, t < n → r < m → (E c).F (f t) (g r) < 0 → 0 < (E c').F (f t) (g r)
  nb : ∀ c c', c ≠ c' → ∀ t t' r r', t < n → t' < n → r < m → r' < m → t ≤ t' + 1 → t' ≤ t + 1 → r ≤ r' + 1 → r' ≤ r + 1 → (t = t' ∨ r = r') →
    (E c).F (f t) (g r) < 0 → 0 ≤ (E c').F (f t') (g r')
  bdA : ∀ c r, r < m → 0 ≤ (E c).F (f 0) (g r) ∧ 0 ≤ (E c).F (f (n - 1)) (g r)
  bdB : ∀ c t, t < n → 0 ≤ (E c).F (f t) (g 0) ∧ 0 ≤ (E c).F (f t) (g (m - 1))

section

variable {κ : Type} {n m : ℕ} {f g : ℕ → ℝ} {E : κ → Ell} {p q : ℝ × ℝ}

theorem T_A (p q : ℝ × ℝ) (t : ZMod n) : T p q (gvec n m f g E (.inl t)) = sv n f t.val p := by simp [T, gvec, sv]

theorem T_B (p q : ℝ × ℝ) (r : ZMod m) : T p q (gvec n m f g E (.inr (.inl r))) = sv m g r.val q := by simp [T, gvec, sv]

theorem T_C (p q : ℝ × ℝ) (c : κ) : T p q (gvec n m f g E (.inr (.inr c))) = T p q (E c).vec := rfl

/-! ## 1. Forms that are >= 0 -/
theorem pos_of_sides (hf : Inc1 n f) (hn : 3 ≤ n) {a0 a1 a2 : ℝ} (h : ∀ t < n, 0 ≤ side n f t 0 * a0 + side n f t 1 * a1 + side n f t 2 * a2) :
    0 ≤ a0 ∧ (a0 = 0 → a1 = 0 ∧ a2 = 0) := by
  have reg : ∀ t, t + 1 < n → 0 ≤ f t * f (t + 1) * a0 - (f t + f (t + 1)) * a1 + a2 := by
    intro t ht
    have := h t (by omega)
    simp only [side, ht, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    linarith
  have cl : 0 ≤ -(f (n - 1) * f 0) * a0 + (f (n - 1) + f 0) * a1 - a2 := by
    have := h (n - 1) (by omega)
    simp only [side, show ¬ n - 1 + 1 < n by omega, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    linarith
  have r0 := reg 0 (by omega)
  have r1 := reg (n - 2) (by omega)
  rw [show n - 2 + 1 = n - 1 by omega] at r1
  simp only [zero_add] at r0
  have m1 := hf 1 (n - 1) (by omega) (by omega)
  have m2 := hf 0 (n - 2) (by omega) (by omega)
  have m3 := hf 0 (n - 1) (by omega) (by omega)
  have k1 : 0 ≤ a1 - f 0 * a0 := by
    by_contra k
    have := mul_pos (sub_pos.2 m1) (neg_pos.2 (not_le.1 k)); linarith
  have k2 : 0 ≤ f (n - 1) * a0 - a1 := by
    by_contra k
    have := mul_pos (sub_pos.2 m2) (neg_pos.2 (not_le.1 k)); linarith
  constructor
  · by_contra k
    have := mul_pos (sub_pos.2 m3) (neg_pos.2 (not_le.1 k)); linarith
  · intro e
    rw [e] at k1 k2 r0 cl
    have e1 : a1 = 0 := by linarith
    rw [e1] at r0 cl
    exact ⟨e1, by linarith⟩

theorem norm_form [NeZero n] [NeZero m] (G : Grid n m f g E) {φ : Dual ℝ (Fin 5 → ℝ)} (h0 : φ ≠ 0) (h : ∀ v, 0 ≤ φ (gvec n m f g E v)) :
    ∃ (c : ℝ) (p q : ℝ × ℝ), 0 < c ∧ φ = c • TL p q := by
  have A := pos_of_sides (a0 := φ (Pi.single 0 1)) (a1 := φ (Pi.single 1 1)) (a2 := φ (Pi.single 2 1)) G.hf G.hn fun t ht => by
    have := h (.inl (t : ZMod n))
    rw [dual5] at this
    simp only [gvec, ZMod.val_natCast_of_lt ht, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    linarith
  have B := pos_of_sides (a0 := φ (Pi.single 0 1)) (a1 := φ (Pi.single 3 1)) (a2 := φ (Pi.single 4 1)) G.hg G.hm fun t ht => by
    have := h (.inr (.inl (t : ZMod m)))
    rw [dual5] at this
    simp only [gvec, ZMod.val_natCast_of_lt ht, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    linarith
  have p0 : 0 < φ (Pi.single 0 1) := by
    refine lt_of_le_of_ne A.1 fun e => h0 (LinearMap.ext fun x => ?_)
    rw [dual5, ← e, (A.2 e.symm).1, (A.2 e.symm).2, (B.2 e.symm).1, (B.2 e.symm).2, LinearMap.zero_apply]; ring
  refine ⟨φ (Pi.single 0 1), (φ (Pi.single 1 1) / φ (Pi.single 0 1), φ (Pi.single 2 1) / φ (Pi.single 0 1)), (φ (Pi.single 3 1) / φ (Pi.single 0 1), φ (Pi.single 4 1) / φ (Pi.single 0 1)), p0, LinearMap.ext fun x => ?_⟩
  rw [dual5, LinearMap.smul_apply, TL_apply, smul_eq_mul]
  simp only [T]
  field_simp

/-! ## 2. Two caps at one point -/
theorem neg_corner {a b F0 F1 F2 F3 : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) (h : (1 - a) * (1 - b) * F0 + a * (1 - b) * F1 + (1 - a) * b * F2 + a * b * F3 < 0) :
    F0 < 0 ∨ F1 < 0 ∨ F2 < 0 ∨ F3 < 0 := by
  by_contra k
  push Not at k
  obtain ⟨k0, k1, k2, k3⟩ := k
  have := mul_nonneg (mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)) k0
  have := mul_nonneg (mul_nonneg a0 (sub_nonneg.2 b1)) k1
  have := mul_nonneg (mul_nonneg (sub_nonneg.2 a1) b0) k2
  have := mul_nonneg (mul_nonneg a0 b0) k3
  linarith

/-- two holes at opposite corners of a grid rectangle: the two negative regions are on two sides of the diagonal -/
theorem diag {a b W0 W1 W2 W3 V0 V1 V2 V3 : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) (s : W0 + W3 = W1 + W2) (s' : V0 + V3 = V1 + V2)
    (h : (1 - a) * (1 - b) * W0 + a * (1 - b) * W1 + (1 - a) * b * W2 + a * b * W3 < 0) (h' : (1 - a) * (1 - b) * V0 + a * (1 - b) * V1 + (1 - a) * b * V2 + a * b * V3 < 0)
    (w0 : W0 < 0) (w1 : 0 ≤ W1) (w2 : 0 ≤ W2) (v3 : V3 < 0) (v1 : 0 ≤ V1) (v2 : 0 ≤ V2) : False := by
  have e : (1 - a) * (1 - b) * W0 + a * (1 - b) * W1 + (1 - a) * b * W2 + a * b * W3 = (1 - a - b) * W0 + a * W1 + b * W2 := by linear_combination a * b * s
  have e' : (1 - a) * (1 - b) * V0 + a * (1 - b) * V1 + (1 - a) * b * V2 + a * b * V3 = (a + b - 1) * V3 + (1 - b) * V1 + (1 - a) * V2 := by linear_combination (1 - a) * (1 - b) * s'
  rw [e] at h
  rw [e'] at h'
  rcases le_total 1 (a + b) with k | k
  · have := mul_nonneg_of_nonpos_of_nonpos (by linarith : 1 - a - b ≤ 0) w0.le
    have := mul_nonneg a0 w1
    have := mul_nonneg b0 w2
    linarith
  · have := mul_nonneg_of_nonpos_of_nonpos (by linarith : a + b - 1 ≤ 0) v3.le
    have := mul_nonneg (sub_nonneg.2 b1) v1
    have := mul_nonneg (sub_nonneg.2 a1) v2
    linarith

theorem diag2 {a b W0 W1 W2 W3 V0 V1 V2 V3 : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) (s : W0 + W3 = W1 + W2) (s' : V0 + V3 = V1 + V2)
    (h : (1 - a) * (1 - b) * W0 + a * (1 - b) * W1 + (1 - a) * b * W2 + a * b * W3 < 0) (h' : (1 - a) * (1 - b) * V0 + a * (1 - b) * V1 + (1 - a) * b * V2 + a * b * V3 < 0)
    (w1 : W1 < 0) (w0 : 0 ≤ W0) (w3 : 0 ≤ W3) (v2 : V2 < 0) (v0 : 0 ≤ V0) (v3 : 0 ≤ V3) : False :=
  diag (a := 1 - a) (b := b) (W0 := W1) (W1 := W0) (W2 := W3) (W3 := W2) (V0 := V1) (V1 := V0) (V2 := V3) (V3 := V2) (by linarith) (by linarith) b0 b1 (by linarith) (by linarith)
    (by convert h using 1; ring) (by convert h' using 1; ring) w1 w0 w3 v2 v0 v3

theorem F_sep (w : Ell) (x x' z z' : ℝ) : w.F x z + w.F x' z' = w.F x' z + w.F x z' := by simp only [Ell.F]; ring

theorem not_both (G : Grid n m f g E) (hp : PG n f p) (hq : PG m g q) {c c' : κ} (hc : c ≠ c') : ¬ (T p q (E c).vec < 0 ∧ T p q (E c').vec < 0) := by
  rintro ⟨h, h'⟩
  obtain ⟨t, a, ht, a0, a1, a2, a3⟩ := pg_chord G.hf G.hn hp
  obtain ⟨r, b, hr, b0, b1, b2, b3⟩ := pg_chord G.hg G.hm hq
  have M := (cap_mean (E c) (G.pos c).1.le (G.pos c).2.le a2 a3 b2 b3).trans_lt h
  have M' := (cap_mean (E c') (G.pos c').1.le (G.pos c').2.le a2 a3 b2 b3).trans_lt h'
  have s := F_sep (E c) (f t) (f (t + 1)) (g r) (g (r + 1))
  have s' := F_sep (E c') (f t) (f (t + 1)) (g r) (g (r + 1))
  -- the neighbours of a hole cell, for both caps
  have N : ∀ {d d' : κ}, d ≠ d' → ∀ t1 r1 t2 r2, (t1 = t ∨ t1 = t + 1) → (r1 = r ∨ r1 = r + 1) → (t2 = t ∨ t2 = t + 1) → (r2 = r ∨ r2 = r + 1) → (t1 = t2 ∨ r1 = r2) →
      (E d).F (f t1) (g r1) < 0 → 0 ≤ (E d').F (f t2) (g r2) := fun hd t1 r1 t2 r2 e1 e2 e3 e4 e5 hF =>
    G.nb _ _ hd t1 t2 r1 r2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e5 hF
  have L : ∀ x : ℕ, x = x ∨ x = x + 1 := fun x => Or.inl rfl
  have R : ∀ x : ℕ, x + 1 = x ∨ x + 1 = x + 1 := fun x => Or.inr rfl
  rcases neg_corner a0 a1 b0 b1 M with w | w | w | w
  · have n1 := N hc t r (t + 1) r (L t) (L r) (R t) (L r) (Or.inr rfl) w
    have n2 := N hc t r t (r + 1) (L t) (L r) (L t) (R r) (Or.inl rfl) w
    have n0 := N hc t r t r (L t) (L r) (L t) (L r) (Or.inl rfl) w
    rcases neg_corner a0 a1 b0 b1 M' with v | v | v | v
    · linarith
    · linarith
    · linarith
    · have m1 := N hc.symm (t + 1) (r + 1) (t + 1) r (R t) (R r) (R t) (L r) (Or.inl rfl) v
      have m2 := N hc.symm (t + 1) (r + 1) t (r + 1) (R t) (R r) (L t) (R r) (Or.inr rfl) v
      exact diag a0 a1 b0 b1 s s' M M' w m1 m2 v n1 n2
  · have n1 := N hc (t + 1) r t r (R t) (L r) (L t) (L r) (Or.inr rfl) w
    have n2 := N hc (t + 1) r (t + 1) (r + 1) (R t) (L r) (R t) (R r) (Or.inl rfl) w
    have n0 := N hc (t + 1) r (t + 1) r (R t) (L r) (R t) (L r) (Or.inl rfl) w
    rcases neg_corner a0 a1 b0 b1 M' with v | v | v | v
    · linarith
    · linarith
    · have m1 := N hc.symm t (r + 1) t r (L t) (R r) (L t) (L r) (Or.inl rfl) v
      have m2 := N hc.symm t (r + 1) (t + 1) (r + 1) (L t) (R r) (R t) (R r) (Or.inr rfl) v
      exact diag2 a0 a1 b0 b1 s s' M M' w m1 m2 v n1 n2
    · linarith
  · have n1 := N hc t (r + 1) t r (L t) (R r) (L t) (L r) (Or.inl rfl) w
    have n2 := N hc t (r + 1) (t + 1) (r + 1) (L t) (R r) (R t) (R r) (Or.inr rfl) w
    have n0 := N hc t (r + 1) t (r + 1) (L t) (R r) (L t) (R r) (Or.inl rfl) w
    rcases neg_corner a0 a1 b0 b1 M' with v | v | v | v
    · linarith
    · have m1 := N hc.symm (t + 1) r t r (R t) (L r) (L t) (L r) (Or.inr rfl) v
      have m2 := N hc.symm (t + 1) r (t + 1) (r + 1) (R t) (L r) (R t) (R r) (Or.inl rfl) v
      exact diag2 a0 a1 b0 b1 s' s M' M v n1 n2 w m1 m2
    · linarith
    · linarith
  · have n1 := N hc (t + 1) (r + 1) (t + 1) r (R t) (R r) (R t) (L r) (Or.inl rfl) w
    have n2 := N hc (t + 1) (r + 1) t (r + 1) (R t) (R r) (L t) (R r) (Or.inr rfl) w
    have n0 := N hc (t + 1) (r + 1) (t + 1) (r + 1) (R t) (R r) (R t) (R r) (Or.inl rfl) w
    rcases neg_corner a0 a1 b0 b1 M' with v | v | v | v
    · have m1 := N hc.symm t r (t + 1) r (L t) (L r) (R t) (L r) (Or.inr rfl) v
      have m2 := N hc.symm t r t (r + 1) (L t) (L r) (L t) (R r) (Or.inl rfl) v
      exact diag a0 a1 b0 b1 s' s M' M v n1 n2 w m1 m2
    · linarith
    · linarith
    · linarith

/-! ## 3. Directions -/
/-- a direction of A x B as a linear form -/
noncomputable def Dl (a b : ℝ × ℝ) : Dual ℝ (Fin 5 → ℝ) where
  toFun e := a.1 * e 1 + a.2 * e 2 + b.1 * e 3 + b.2 * e 4
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' k x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem Dl_apply (a b : ℝ × ℝ) (e : Fin 5 → ℝ) : Dl a b e = a.1 * e 1 + a.2 * e 2 + b.1 * e 3 + b.2 * e 4 := rfl

theorem Dl_A (a b : ℝ × ℝ) (t : ZMod n) : Dl a b (gvec n m f g E (.inl t)) = a.1 * side n f t.val 1 + a.2 * side n f t.val 2 := by simp [Dl_apply, gvec]

theorem Dl_B (a b : ℝ × ℝ) (r : ZMod m) : Dl a b (gvec n m f g E (.inr (.inl r))) = b.1 * side m g r.val 1 + b.2 * side m g r.val 2 := by simp [Dl_apply, gvec]

/-- the zeros of T(p,q) span a hyperplane -/
def Rk (n m : ℕ) (f g : ℕ → ℝ) (E : κ → Ell) (p q : ℝ × ℝ) : Prop :=
  ∀ D : Dual ℝ (Fin 5 → ℝ), (∀ v, T p q (gvec n m f g E v) = 0 → D (gvec n m f g E v) = 0) → ∃ c : ℝ, D = c • TL p q

theorem Rk.dir (h : Rk n m f g E p q) {a b : ℝ × ℝ} (hD : ∀ v, T p q (gvec n m f g E v) = 0 → Dl a b (gvec n m f g E v) = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨c, e⟩ := h _ hD
  have e0 := LinearMap.congr_fun e (Pi.single 0 1)
  have c0 : c = 0 := by
    rw [LinearMap.smul_apply, TL_apply] at e0
    simpa [Dl_apply, T] using e0.symm
  rw [c0, zero_smul] at e
  have e1 := LinearMap.congr_fun e (Pi.single 1 1)
  have e2 := LinearMap.congr_fun e (Pi.single 2 1)
  have e3 := LinearMap.congr_fun e (Pi.single 3 1)
  have e4 := LinearMap.congr_fun e (Pi.single 4 1)
  simp [Dl_apply] at e1 e2 e3 e4
  exact ⟨Prod.ext e1 e2, Prod.ext e3 e4⟩

/-- two directions that stay in A x B: one of them keeps all caps that are zero -/
theorem dirs (G : Grid n m f g E) {a b a' b' : ℝ × ℝ}
    (h : ∀ s t : ℝ, ∃ ε : ℝ, 0 < ε ∧ PG n f (p + ε • (s • a + t • a')) ∧ PG m g (q + ε • (s • b + t • b'))) :
    ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ c, T p q (E c).vec = 0 → Dl (s • a + t • a') (s • b + t • b') (E c).vec = 0 := by
  obtain ⟨s, t, h1, h2⟩ := two_dir {c | T p q (E c).vec = 0} (fun c => Dl a b (E c).vec) (fun c => Dl a' b' (E c).vec) (by
    intro w hw w' hw' hne s t ⟨k, k'⟩
    obtain ⟨ε, e0, hp, hq⟩ := h s t
    refine not_both G hp hq hne ⟨?_, ?_⟩
    · have e : T (p + ε • (s • a + t • a')) (q + ε • (s • b + t • b')) (E w).vec = T p q (E w).vec + ε * (s * Dl a b (E w).vec + t * Dl a' b' (E w).vec) := by
        simp only [T, Dl_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hw0 : T p q (E w).vec = 0 := hw
      rw [e, hw0, zero_add]; exact mul_neg_of_pos_of_neg e0 k
    · have e : T (p + ε • (s • a + t • a')) (q + ε • (s • b + t • b')) (E w').vec = T p q (E w').vec + ε * (s * Dl a b (E w').vec + t * Dl a' b' (E w').vec) := by
        simp only [T, Dl_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hw0 : T p q (E w').vec = 0 := hw'
      rw [e, hw0, zero_add]; exact mul_neg_of_pos_of_neg e0 k')
  refine ⟨s, t, h1, fun c hc => ?_⟩
  have := h2 c hc
  simp only [Dl_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
  linarith

theorem sv_add (t : ℕ) (p d : ℝ × ℝ) (δ : ℝ) : sv n f t (p + δ • d) = sv n f t p + δ * (d.1 * side n f t 1 + d.2 * side n f t 2) := by
  simp only [sv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem inner_dir (h : ∀ t < n, 0 < sv n f t p) (d : ℝ × ℝ) : ∃ ε : ℝ, 0 < ε ∧ PG n f (p + ε • d) := by
  obtain ⟨ε, e0, he⟩ := small n (fun t => sv n f t p) (fun t => d.1 * side n f t 1 + d.2 * side n f t 2) h
  exact ⟨ε, e0, fun t ht => by rw [sv_add]; exact he ε e0.le le_rfl t ht⟩

/-- p is not inside A -/
theorem no_innerA (G : Grid n m f g E) (hq : PG m g q) (hr : Rk n m f g E p q) (h : ∀ t < n, 0 < sv n f t p) [NeZero n] : False := by
  obtain ⟨s, t, h1, h2⟩ := dirs (p := p) (q := q) (a := (1, 0)) (b := 0) (a' := (0, 1)) (b' := 0) G (fun s t => by
    obtain ⟨ε, e0, he⟩ := inner_dir h (s • ((1, 0) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ))
    exact ⟨ε, e0, he, by simpa using hq⟩)
  have := (hr.dir (a := s • ((1, 0) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ)) (b := s • (0 : ℝ × ℝ) + t • (0 : ℝ × ℝ)) (by
    rintro (i | j | c) hv
    · rw [T_A] at hv; exact absurd hv (h _ (ZMod.val_lt i)).ne'
    · rw [Dl_B]; simp
    · exact h2 c hv)).1
  have e1 := congrArg Prod.fst this
  have e2 := congrArg Prod.snd this
  simp at e1 e2
  rcases h1 with k | k
  · exact k e1
  · exact k e2

theorem no_innerB (G : Grid n m f g E) (hp : PG n f p) (hr : Rk n m f g E p q) (h : ∀ t < m, 0 < sv m g t q) [NeZero m] : False := by
  obtain ⟨s, t, h1, h2⟩ := dirs (p := p) (q := q) (a := 0) (b := (1, 0)) (a' := 0) (b' := (0, 1)) G (fun s t => by
    obtain ⟨ε, e0, he⟩ := inner_dir h (s • ((1, 0) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ))
    exact ⟨ε, e0, by simpa using hp, he⟩)
  have := (hr.dir (a := s • (0 : ℝ × ℝ) + t • (0 : ℝ × ℝ)) (b := s • ((1, 0) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ)) (by
    rintro (i | j | c) hv
    · rw [Dl_A]; simp
    · rw [T_B] at hv; exact absurd hv (h _ (ZMod.val_lt j)).ne'
    · exact h2 c hv)).2
  have e1 := congrArg Prod.fst this
  have e2 := congrArg Prod.snd this
  simp at e1 e2
  rcases h1 with k | k
  · exact k e1
  · exact k e2

/-! ## 4. Points inside a side -/
/-- p is inside the segment of two different points of the polygon -/
structure Seg (n : ℕ) (f : ℕ → ℝ) (p P Q : ℝ × ℝ) (θ : ℝ) : Prop where
  hP : PG n f P
  hQ : PG n f Q
  ne : P ≠ Q
  t0 : 0 < θ
  t1 : θ < 1
  e : p = mx θ P Q

theorem Seg.move {P Q : ℝ × ℝ} {θ : ℝ} (S : Seg n f p P Q θ) (s : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε → PG n f (p + δ • (s • (Q - P))) := by
  obtain ⟨ε, e0, he⟩ := small 2 (fun i => if i = 0 then θ else 1 - θ) (fun i => if i = 0 then s else -s) (by
    intro t _
    by_cases k : t = 0
    · simp only [k, if_true]; exact S.t0
    · simp only [k, if_false]; linarith [S.t1])
  refine ⟨ε, e0, fun δ d0 d1 => ?_⟩
  have a := he δ d0 d1 0 (by omega)
  have b := he δ d0 d1 1 (by omega)
  simp only [if_true, one_ne_zero, if_false] at a b
  have : p + δ • (s • (Q - P)) = mx (θ + δ * s) P Q := by
    rw [S.e]
    refine Prod.ext ?_ ?_ <;> simp only [mx, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
  rw [this]
  exact pg_mx S.hP S.hQ a (by linarith)

/-- a side that is zero inside a segment is zero along it -/
theorem Seg.side {P Q : ℝ × ℝ} {θ : ℝ} (S : Seg n f p P Q θ) {t : ℕ} (ht : t < n) (h : sv n f t p = 0) :
    (Q - P).1 * PT4.Arith.side n f t 1 + (Q - P).2 * PT4.Arith.side n f t 2 = 0 := by
  rw [S.e, sv_mx] at h
  have a := mul_nonneg (by linarith [S.t1] : 0 ≤ 1 - θ) (S.hP t ht)
  have b := mul_nonneg S.t0.le (S.hQ t ht)
  have a0 : sv n f t P = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) a)).resolve_left (by linarith [S.t1])
  have b0 : sv n f t Q = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) b)).resolve_left S.t0.ne'
  simp only [sv] at a0 b0
  simp only [Prod.fst_sub, Prod.snd_sub]
  linarith

theorem no_segs (G : Grid n m f g E) (hr : Rk n m f g E p q) {P Q P' Q' : ℝ × ℝ} {θ η : ℝ} (S : Seg n f p P Q θ) (S' : Seg m g q P' Q' η) [NeZero n] [NeZero m] : False := by
  obtain ⟨s, t, h1, h2⟩ := dirs (p := p) (q := q) (a := Q - P) (b := 0) (a' := 0) (b' := Q' - P') G (fun s t => by
    obtain ⟨ε, e0, he⟩ := S.move s
    obtain ⟨ε', e0', he'⟩ := S'.move t
    refine ⟨min ε ε', lt_min e0 e0', ?_, ?_⟩
    · have := he (min ε ε') (lt_min e0 e0').le (min_le_left _ _)
      simpa using this
    · have := he' (min ε ε') (lt_min e0 e0').le (min_le_right _ _)
      simpa using this)
  obtain ⟨e1, e2⟩ := hr.dir (a := s • (Q - P) + t • (0 : ℝ × ℝ)) (b := s • (0 : ℝ × ℝ) + t • (Q' - P')) (by
    rintro (i | j | c) hv
    · rw [T_A] at hv
      rw [Dl_A]
      have := S.side (ZMod.val_lt i) hv
      simp only [smul_zero, add_zero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination s * this
    · rw [T_B] at hv
      rw [Dl_B]
      have := S'.side (ZMod.val_lt j) hv
      simp only [smul_zero, zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination t * this
    · exact h2 c hv)
  rw [smul_zero, add_zero, smul_eq_zero] at e1
  rw [smul_zero, zero_add, smul_eq_zero] at e2
  rcases h1 with k | k
  · exact S.ne (sub_eq_zero.1 (e1.resolve_left k)).symm
  · exact S'.ne (sub_eq_zero.1 (e2.resolve_left k)).symm

/-- inside a side of A some cap is zero and not constant -/
theorem segA (hr : Rk n m f g E p q) {P Q : ℝ × ℝ} {θ : ℝ} (S : Seg n f p P Q θ) [NeZero n] : ∃ c, (1 - θ) * T P q (E c).vec + θ * T Q q (E c).vec = 0 ∧ T P q (E c).vec ≠ T Q q (E c).vec := by
  by_contra k
  push Not at k
  have := (hr.dir (a := Q - P) (b := 0) (by
    rintro (i | j | c) hv
    · rw [T_A] at hv; rw [Dl_A]; exact S.side (ZMod.val_lt i) hv
    · rw [Dl_B]; simp
    · have e : T p q (E c).vec = (1 - θ) * T P q (E c).vec + θ * T Q q (E c).vec := by rw [S.e]; simp only [T, mx]; ring
      have h := k c (by rw [← e]; exact hv)
      show Dl (Q - P) 0 (E c).vec = 0
      simp only [T] at h
      simp only [Dl_apply, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
      linarith)).1
  exact S.ne (sub_eq_zero.1 this).symm

theorem segB (hr : Rk n m f g E p q) {P Q : ℝ × ℝ} {θ : ℝ} (S : Seg m g q P Q θ) [NeZero m] : ∃ c, (1 - θ) * T p P (E c).vec + θ * T p Q (E c).vec = 0 ∧ T p P (E c).vec ≠ T p Q (E c).vec := by
  by_contra k
  push Not at k
  have := (hr.dir (a := 0) (b := Q - P) (by
    rintro (i | j | c) hv
    · rw [Dl_A]; simp
    · rw [T_B] at hv; rw [Dl_B]; exact S.side (ZMod.val_lt j) hv
    · have e : T p q (E c).vec = (1 - θ) * T p P (E c).vec + θ * T p Q (E c).vec := by rw [S.e]; simp only [T, mx]; ring
      have h := k c (by rw [← e]; exact hv)
      show Dl 0 (Q - P) (E c).vec = 0
      simp only [T] at h
      simp only [Dl_apply, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
      linarith)).2
  exact S.ne (sub_eq_zero.1 this).symm

theorem pt_ne {x y : ℝ} (h : x ≠ y) : pt x ≠ pt y := fun e => h (congrArg Prod.fst e)

/-- THE EXTREME FORMS: open cells and zeros of a cap on a grid edge -/
theorem extreme [NeZero n] [NeZero m] (G : Grid n m f g E) (hp : PG n f p) (hq : PG m g q) (hr : Rk n m f g E p q) :
    (∃ t r, t < n ∧ r < m ∧ p = pt (f t) ∧ q = pt (g r)) ∨
    ∃ t r t' r' θ c, t < n ∧ r < m ∧ t' < n ∧ r' < m ∧ t ≤ t' + 1 ∧ t' ≤ t + 1 ∧ r ≤ r' + 1 ∧ r' ≤ r + 1 ∧ (t = t' ∨ r = r') ∧ 0 < θ ∧ θ < 1 ∧
      (∀ x, T p q x = (1 - θ) * T (pt (f t)) (pt (g r)) x + θ * T (pt (f t')) (pt (g r')) x) ∧
      (1 - θ) * (E c).F (f t) (g r) + θ * (E c).F (f t') (g r') = 0 ∧ (E c).F (f t) (g r) ≠ (E c).F (f t') (g r') := by
  have l1 : n - 1 < n := by have := G.hn; omega
  have l2 : m - 1 < m := by have := G.hm; omega
  have n0 : 0 < n := by omega
  have m0 : 0 < m := by omega
  -- a closing side of A gives a cap with two values >= 0 and mean 0
  have two : ∀ {a b θ : ℝ}, 0 < θ → θ < 1 → 0 ≤ a → 0 ≤ b → (1 - θ) * a + θ * b = 0 → a = b := by
    intro a b θ t0 t1 ha hb h
    have h1 := mul_nonneg (by linarith : 0 ≤ 1 - θ) ha
    have h2 := mul_nonneg t0.le hb
    have a0 : a = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) h1)).resolve_left (by linarith)
    have b0 : b = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) h2)).resolve_left t0.ne'
    rw [a0, b0]
  have segs : ∀ {t θ}, t + 1 < n → 0 < θ → θ < 1 → p = mx θ (pt (f t)) (pt (f (t + 1))) → Seg n f p (pt (f t)) (pt (f (t + 1))) θ := fun ht t0 t1 e =>
    ⟨pg_pt G.hf G.hn (by omega), pg_pt G.hf G.hn ht, pt_ne (G.hf _ _ (by omega) ht).ne, t0, t1, e⟩
  have segc : ∀ {θ}, 0 < θ → θ < 1 → p = mx θ (pt (f 0)) (pt (f (n - 1))) → Seg n f p (pt (f 0)) (pt (f (n - 1))) θ := fun t0 t1 e =>
    ⟨pg_pt G.hf G.hn n0, pg_pt G.hf G.hn l1, pt_ne (G.hf _ _ (by have := G.hn; omega) l1).ne, t0, t1, e⟩
  have segs' : ∀ {t θ}, t + 1 < m → 0 < θ → θ < 1 → q = mx θ (pt (g t)) (pt (g (t + 1))) → Seg m g q (pt (g t)) (pt (g (t + 1))) θ := fun ht t0 t1 e =>
    ⟨pg_pt G.hg G.hm (by omega), pg_pt G.hg G.hm ht, pt_ne (G.hg _ _ (by omega) ht).ne, t0, t1, e⟩
  have segc' : ∀ {θ}, 0 < θ → θ < 1 → q = mx θ (pt (g 0)) (pt (g (m - 1))) → Seg m g q (pt (g 0)) (pt (g (m - 1))) θ := fun t0 t1 e =>
    ⟨pg_pt G.hg G.hm m0, pg_pt G.hg G.hm l2, pt_ne (G.hg _ _ (by have := G.hm; omega) l2).ne, t0, t1, e⟩
  rcases pg_cases G.hf G.hn hp with ⟨t, ht, ep⟩ | ⟨t, θ, ht, t0, t1, ep⟩ | ⟨θ, t0, t1, ep⟩ | h
  · rcases pg_cases G.hg G.hm hq with ⟨r, hr', eq⟩ | ⟨r, η, hr', s0, s1, eq⟩ | ⟨η, s0, s1, eq⟩ | h'
    · exact Or.inl ⟨t, r, ht, hr', ep, eq⟩
    · obtain ⟨c, c1, c2⟩ := segB hr (segs' hr' s0 s1 eq)
      rw [ep, T_vec, T_vec] at c1 c2
      refine Or.inr ⟨t, r, t, r + 1, η, c, ht, by omega, ht, hr', by omega, by omega, by omega, by omega, Or.inl rfl, s0, s1, fun x => ?_, c1, c2⟩
      rw [ep, eq]; simp only [T, mx]; ring
    · obtain ⟨c, c1, c2⟩ := segB hr (segc' s0 s1 eq)
      rw [ep, T_vec, T_vec] at c1 c2
      exact absurd (two s0 s1 (G.bdB c t ht).1 (G.bdB c t ht).2 c1) c2
    · exact (no_innerB G hp hr h').elim
  · rcases pg_cases G.hg G.hm hq with ⟨r, hr', eq⟩ | ⟨r, η, hr', s0, s1, eq⟩ | ⟨η, s0, s1, eq⟩ | h'
    · obtain ⟨c, c1, c2⟩ := segA hr (segs ht t0 t1 ep)
      rw [eq, T_vec, T_vec] at c1 c2
      refine Or.inr ⟨t, r, t + 1, r, θ, c, by omega, hr', ht, hr', by omega, by omega, by omega, by omega, Or.inr rfl, t0, t1, fun x => ?_, c1, c2⟩
      rw [ep, eq]; simp only [T, mx]; ring
    · exact (no_segs G hr (segs ht t0 t1 ep) (segs' hr' s0 s1 eq)).elim
    · exact (no_segs G hr (segs ht t0 t1 ep) (segc' s0 s1 eq)).elim
    · exact (no_innerB G hp hr h').elim
  · rcases pg_cases G.hg G.hm hq with ⟨r, hr', eq⟩ | ⟨r, η, hr', s0, s1, eq⟩ | ⟨η, s0, s1, eq⟩ | h'
    · obtain ⟨c, c1, c2⟩ := segA hr (segc t0 t1 ep)
      rw [eq, T_vec, T_vec] at c1 c2
      exact absurd (two t0 t1 (G.bdA c r hr').1 (G.bdA c r hr').2 c1) c2
    · exact (no_segs G hr (segc t0 t1 ep) (segs' hr' s0 s1 eq)).elim
    · exact (no_segs G hr (segc t0 t1 ep) (segc' s0 s1 eq)).elim
    · exact (no_innerB G hp hr h').elim
  · exact (no_innerA G hq hr h).elim

end

section

variable {κ : Type} {n m : ℕ} {f g f' g' : ℕ → ℝ} {E E' : κ → Ell}

/-- the same signs at all cells -/
def Same (n m : ℕ) (f g f' g' : ℕ → ℝ) (E E' : κ → Ell) : Prop := ∀ c t r, t < n → r < m →
  ((E c).F (f t) (g r) < 0 ↔ (E' c).F (f' t) (g' r) < 0) ∧ ((E c).F (f t) (g r) = 0 ↔ (E' c).F (f' t) (g' r) = 0)

theorem Same.pos (S : Same n m f g f' g' E E') {c : κ} {t r : ℕ} (ht : t < n) (hr : r < m) : 0 < (E c).F (f t) (g r) ↔ 0 < (E' c).F (f' t) (g' r) := by
  obtain ⟨a, b⟩ := S c t r ht hr
  constructor
  · intro h
    rcases lt_trichotomy ((E' c).F (f' t) (g' r)) 0 with k | k | k
    · exact absurd (a.2 k) (by linarith)
    · exact absurd (b.2 k) h.ne'
    · exact k
  · intro h
    rcases lt_trichotomy ((E c).F (f t) (g r)) 0 with k | k | k
    · exact absurd (a.1 k) (by linarith)
    · exact absurd (b.1 k) h.ne'
    · exact k

/-- a cell has the same sides in both grids -/
theorem side_same [NeZero n] [NeZero m] (G : Grid n m f g E) (G' : Grid n m f' g' E') {t r : ℕ} (ht : t < n) (hr : r < m) (v : ZMod n ⊕ ZMod m) :
    0 ≤ T (pt (f t)) (pt (g r)) (gvec n m f g E (v.elim .inl fun j => .inr (.inl j))) ∧ 0 ≤ T (pt (f' t)) (pt (g' r)) (gvec n m f' g' E' (v.elim .inl fun j => .inr (.inl j))) ∧
    (T (pt (f t)) (pt (g r)) (gvec n m f g E (v.elim .inl fun j => .inr (.inl j))) = 0 ↔ T (pt (f' t)) (pt (g' r)) (gvec n m f' g' E' (v.elim .inl fun j => .inr (.inl j))) = 0) := by
  rcases v with i | j
  · simp only [Sum.elim_inl, T_A]
    have a := sv_pt G.hf G.hn (ZMod.val_lt i) ht
    have b := sv_pt G'.hf G'.hn (ZMod.val_lt i) ht
    exact ⟨a.1, b.1, a.2.trans b.2.symm⟩
  · simp only [Sum.elim_inr, T_B]
    have a := sv_pt G.hg G.hm (ZMod.val_lt j) hr
    have b := sv_pt G'.hg G'.hm (ZMod.val_lt j) hr
    exact ⟨a.1, b.1, a.2.trans b.2.symm⟩

/-- the zero of a cap on a grid edge has a partner in the other grid -/
theorem edge [NeZero n] [NeZero m] (G : Grid n m f g E) (G' : Grid n m f' g' E') (S : Same n m f g f' g' E E') {t r t' r' : ℕ} (ht : t < n) (hr : r < m) (ht' : t' < n) (hr' : r' < m)
    (h1 : t ≤ t' + 1) (h2 : t' ≤ t + 1) (h3 : r ≤ r' + 1) (h4 : r' ≤ r + 1) (h5 : t = t' ∨ r = r') {θ : ℝ} (t0 : 0 < θ) (t1 : θ < 1) {c : κ}
    (e : (1 - θ) * (E c).F (f t) (g r) + θ * (E c).F (f t') (g r') = 0) (hc : (E c).F (f t) (g r) < 0) :
    ∃ φ' : Dual ℝ (Fin 5 → ℝ), (∀ v, 0 ≤ φ' (gvec n m f' g' E' v)) ∧
      ∀ v, φ' (gvec n m f' g' E' v) = 0 ↔ (1 - θ) * T (pt (f t)) (pt (g r)) (gvec n m f g E v) + θ * T (pt (f t')) (pt (g r')) (gvec n m f g E v) = 0 := by
  have hc1 : 0 < (E c).F (f t') (g r') := by
    have := mul_pos (sub_pos.2 t1) (neg_pos.2 hc)
    by_contra k
    have := mul_nonneg t0.le (neg_nonneg.2 (not_lt.1 k))
    linarith
  have a0 := (S c t r ht hr).1.1 hc
  have a1 := (S.pos ht' hr').1 hc1
  have d : 0 < (E' c).F (f' t') (g' r') - (E' c).F (f' t) (g' r) := by linarith
  obtain ⟨η, s0, s1, es⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ (1 - η) * (E' c).F (f' t) (g' r) + η * (E' c).F (f' t') (g' r') = 0 := by
    refine ⟨-(E' c).F (f' t) (g' r) / ((E' c).F (f' t') (g' r') - (E' c).F (f' t) (g' r)), div_pos (by linarith) d, by rw [div_lt_one d]; linarith, ?_⟩
    field_simp; ring
  -- a sum of two terms >= 0
  have sum0 : ∀ {a b η : ℝ}, 0 < η → η < 1 → 0 ≤ a → 0 ≤ b → 0 ≤ (1 - η) * a + η * b ∧ ((1 - η) * a + η * b = 0 ↔ a = 0 ∧ b = 0) := by
    intro a b η t0 t1 ha hb
    have h1 := mul_nonneg (by linarith : 0 ≤ 1 - η) ha
    have h2 := mul_nonneg t0.le hb
    refine ⟨by linarith, fun h => ⟨(mul_eq_zero.1 (le_antisymm (by linarith) h1)).resolve_left (by linarith), (mul_eq_zero.1 (le_antisymm (by linarith) h2)).resolve_left t0.ne'⟩, ?_⟩
    rintro ⟨rfl, rfl⟩; ring
  have key : ∀ v, 0 ≤ (1 - η) * T (pt (f' t)) (pt (g' r)) (gvec n m f' g' E' v) + η * T (pt (f' t')) (pt (g' r')) (gvec n m f' g' E' v) ∧
      ((1 - η) * T (pt (f' t)) (pt (g' r)) (gvec n m f' g' E' v) + η * T (pt (f' t')) (pt (g' r')) (gvec n m f' g' E' v) = 0 ↔
        (1 - θ) * T (pt (f t)) (pt (g r)) (gvec n m f g E v) + θ * T (pt (f t')) (pt (g r')) (gvec n m f g E v) = 0) := by
    have sd : ∀ v : ZMod n ⊕ ZMod m, _ := fun v => side_same G G' ht hr v
    have sd' : ∀ v : ZMod n ⊕ ZMod m, _ := fun v => side_same G G' ht' hr' v
    rintro (i | j | c')
    · have x := sd (.inl i); have y := sd' (.inl i)
      simp only [Sum.elim_inl] at x y
      refine ⟨(sum0 s0 s1 x.2.1 y.2.1).1, ?_⟩
      rw [(sum0 s0 s1 x.2.1 y.2.1).2, (sum0 t0 t1 x.1 y.1).2, x.2.2, y.2.2]
    · have x := sd (.inr j); have y := sd' (.inr j)
      simp only [Sum.elim_inr] at x y
      refine ⟨(sum0 s0 s1 x.2.1 y.2.1).1, ?_⟩
      rw [(sum0 s0 s1 x.2.1 y.2.1).2, (sum0 t0 t1 x.1 y.1).2, x.2.2, y.2.2]
    · simp only [T_C, T_vec]
      by_cases hcc : c = c'
      · subst hcc
        exact ⟨es.ge, ⟨fun _ => e, fun _ => es⟩⟩
      · have x := G.nb0 c c' hcc t r ht hr hc
        have y := G.nb c c' hcc t t' r r' ht ht' hr hr' h1 h2 h3 h4 h5 hc
        have x' := G'.nb0 c c' hcc t r ht hr a0
        have y' := G'.nb c c' hcc t t' r r' ht ht' hr hr' h1 h2 h3 h4 h5 a0
        refine ⟨(sum0 s0 s1 x'.le y').1, ⟨fun k => absurd ((sum0 s0 s1 x'.le y').2.1 k).1 x'.ne', fun k => absurd ((sum0 t0 t1 x.le y).2.1 k).1 x.ne'⟩⟩
  refine ⟨(1 - η) • TL (pt (f' t)) (pt (g' r)) + η • TL (pt (f' t')) (pt (g' r')), fun v => ?_, fun v => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, TL_apply, smul_eq_mul]; exact (key v).1
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, TL_apply, smul_eq_mul]; exact (key v).2

/-- THE LATTICE LEMMA: each zero set of a form >= 0 of the first grid is a zero set of a form >= 0 of the second grid -/
theorem lattice [NeZero n] [NeZero m] [Finite κ] (G : Grid n m f g E) (G' : Grid n m f' g' E') (S : Same n m f g f' g' E E') (φ : Dual ℝ (Fin 5 → ℝ)) (h : ∀ v, 0 ≤ φ (gvec n m f g E v)) :
    ∃ φ' : Dual ℝ (Fin 5 → ℝ), (∀ v, 0 ≤ φ' (gvec n m f' g' E' v)) ∧ ∀ v, φ' (gvec n m f' g' E' v) = 0 ↔ φ (gvec n m f g E v) = 0 := by
  have hs : ∀ D : Dual ℝ (Fin 5 → ℝ), (∀ v, D (gvec n m f g E v) = 0) → D = 0 := by
    intro D hD
    by_contra k
    obtain ⟨c, p, q, c0, e⟩ := norm_form G k fun v => (hD v).ge
    obtain ⟨c', p', q', c0', e'⟩ := norm_form G (φ := -D) (neg_ne_zero.2 k) fun v => by rw [LinearMap.neg_apply, hD v, neg_zero]
    have x := LinearMap.congr_fun e (Pi.single 0 1)
    have x' := LinearMap.congr_fun e' (Pi.single 0 1)
    rw [LinearMap.smul_apply, TL_apply] at x x'
    rw [LinearMap.neg_apply] at x'
    simp [T] at x x'
    linarith
  refine cone_ind (gvec n m f g E) hs (fun Z => ∃ φ' : Dual ℝ (Fin 5 → ℝ), (∀ v, 0 ≤ φ' (gvec n m f' g' E' v)) ∧ ∀ v, φ' (gvec n m f' g' E' v) = 0 ↔ v ∈ Z) ?_ ?_ ?_ φ h
  · exact ⟨0, fun v => le_rfl, fun v => by simp⟩
  · rintro Z Z' ⟨a, a1, a2⟩ ⟨b, b1, b2⟩
    refine ⟨a + b, fun v => add_nonneg (a1 v) (b1 v), fun v => ?_⟩
    rw [LinearMap.add_apply, add_eq_zero_iff_of_nonneg (a1 v) (b1 v), a2, b2]; rfl
  · intro φ h0 h hr
    obtain ⟨k, p, q, k0, e⟩ := norm_form G h0 h
    have val : ∀ v, φ (gvec n m f g E v) = k * T p q (gvec n m f g E v) := fun v => by rw [e]; rfl
    have nn : ∀ v, 0 ≤ T p q (gvec n m f g E v) := fun v => nonneg_of_mul_nonneg_right (by rw [← val]; exact h v) k0
    have z : ∀ v, φ (gvec n m f g E v) = 0 ↔ T p q (gvec n m f g E v) = 0 := fun v => by rw [val, mul_eq_zero]; exact ⟨fun x => x.resolve_left k0.ne', Or.inr⟩
    have hp : PG n f p := fun t ht => by have := nn (.inl (t : ZMod n)); rwa [T_A, ZMod.val_natCast_of_lt ht] at this
    have hq : PG m g q := fun t ht => by have := nn (.inr (.inl (t : ZMod m))); rwa [T_B, ZMod.val_natCast_of_lt ht] at this
    have rk : Rk n m f g E p q := by
      intro D hD
      obtain ⟨c, hc⟩ := hr D fun v x => hD v ((z v).1 x)
      exact ⟨c * k, by rw [hc, e, smul_smul]⟩
    suffices H : ∃ φ' : Dual ℝ (Fin 5 → ℝ), (∀ v, 0 ≤ φ' (gvec n m f' g' E' v)) ∧ ∀ v, φ' (gvec n m f' g' E' v) = 0 ↔ T p q (gvec n m f g E v) = 0 by
      obtain ⟨φ', a, b⟩ := H
      exact ⟨φ', a, fun v => by rw [b]; exact (z v).symm⟩
    rcases extreme G hp hq rk with ⟨t, r, ht, hr', ep, eq⟩ | ⟨t, r, t', r', θ, c, ht, hr', ht', hr'', h1, h2, h3, h4, h5, t0, t1, ex, e0, ne⟩
    · refine ⟨TL (pt (f' t)) (pt (g' r)), ?_, ?_⟩
      · rintro (i | j | c)
        · exact (side_same G G' ht hr' (.inl i)).2.1
        · exact (side_same G G' ht hr' (.inr j)).2.1
        · have := nn (.inr (.inr c))
          rw [ep, eq, T_C, T_vec] at this
          rw [TL_apply, T_C, T_vec]
          exact not_lt.1 fun x => absurd ((S c t r ht hr').1.2 x) (not_lt.2 this)
      · rintro (i | j | c)
        · rw [ep, eq]; exact (side_same G G' ht hr' (.inl i)).2.2.symm
        · rw [ep, eq]; exact (side_same G G' ht hr' (.inr j)).2.2.symm
        · rw [ep, eq, TL_apply, T_C, T_vec, T_C, T_vec]; exact (S c t r ht hr').2.symm
    · rcases lt_trichotomy ((E c).F (f t) (g r)) 0 with x | x | x
      · obtain ⟨φ', a, b⟩ := edge G G' S ht hr' ht' hr'' h1 h2 h3 h4 h5 t0 t1 e0 x
        exact ⟨φ', a, fun v => by rw [b, ex]⟩
      · rw [x, mul_zero, zero_add, mul_eq_zero] at e0
        exact absurd (x.trans (e0.resolve_left t0.ne').symm) ne
      · have y : (E c).F (f t') (g r') < 0 := by
          by_contra k
          have := mul_pos (sub_pos.2 t1) x
          have := mul_nonneg t0.le (not_lt.1 k)
          linarith
        obtain ⟨φ', a, b⟩ := edge G G' S ht' hr'' ht hr' h2 h1 h4 h3 (h5.imp Eq.symm Eq.symm) (θ := 1 - θ) (by linarith) (by linarith) (by linear_combination e0) y
        exact ⟨φ', a, fun v => by rw [b, ex]; constructor <;> intro x <;> linear_combination x⟩

end

end PT4.Cls
