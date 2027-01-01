/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalSystems.ProjectiveClasses
public import Library.LocalSystems.LiftedCaps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The caps of C₀ over a local ring, and adapted vectors

HAND PROOF. Let α_x ∈ A² be points with the residues (x, x²) for the columns x, with α_k = (k, k²) for the integer columns.
(1) The line through two points with different residues a, b of the first coordinate: there are c₀, c₁ with c₀ + c₁ α₁ + α₂ = 0 at both points; the residues are ab and -(a+b).
(2) Three points with the residues x < y < x' have a determinant with the residue (y-x)(x'-x)(x'-y), which is a unit. So there is an affine function f that is 0 at the first and the third point and -1 at the second, and its residue is (t-x)(t-x')/((y-x)(x'-y)). The function f + ½(z-j)(z-j-1) has at the cells in the three columns the same values as the cap D'_y(j).
All rim cells of this cap are in the three columns: at an integer z the number ½(z-j)(z-j-1) is at least 0, so (t-x)(t-x') ≤ 0.
(3) The rim of each other cap of C₀ has cells only in integer columns. For a cap of the row services and a level cap the rim is in the columns > N₁. For D(i,j), X(i,j) with integers i, j the equation at an integer z gives (t-i-½)² = 9/4 or 1/4, and (t-i)² = 4, 1 or 0. So the constant vector is 0 at the rim cells over A.

FIDELITY. `ext α` is the family (α_x) for x ∈ Y with α_x = (x, x²) for the other real numbers x; only the integer columns are used. -/

open scoped Matrix
open Module PT4.Red PT4.Arith PT4.Cls PT4.LocSch PT4.PapLay

namespace PT4.LocSys

section
variable {A : Type} [CommRing A] [Algebra ℝ A]

/-- the family with α_x = (x, x²) for x ∉ Y -/
noncomputable def ext {Y : Finset ℝ} (α : {x // x ∈ Y} → A × A) (x : ℝ) : A × A := by
  classical exact if h : x ∈ Y then α ⟨x, h⟩ else ptA (algebraMap ℝ A x)

theorem ext_mem {Y : Finset ℝ} (α : {x // x ∈ Y} → A × A) (x : {x // x ∈ Y}) : ext α x.1 = α x := by simp [ext, x.2]

theorem ext_not {Y : Finset ℝ} (α : {x // x ∈ Y} → A × A) {x : ℝ} (h : x ∉ Y) : ext α x = ptA (algebraMap ℝ A x) := by simp [ext, h]

/-- the line through two points -/
theorem line (L : Loc A) {p q : A × A} {a b : ℝ} (hp : L.π p.1 = a ∧ L.π p.2 = a ^ 2) (hq : L.π q.1 = b ∧ L.π q.2 = b ^ 2) (h : a ≠ b) :
    ∃ c₀ c₁ : A, L.π c₀ = a * b ∧ L.π c₁ = -(a + b) ∧ c₀ + c₁ * p.1 + p.2 = 0 ∧ c₀ + c₁ * q.1 + q.2 = 0 := by
  have u : IsUnit (q.1 - p.1) := L.unit (by rw [map_sub, hp.1, hq.1]; exact sub_ne_zero.2 h.symm)
  obtain ⟨i, hi⟩ : ∃ i, i * (q.1 - p.1) = 1 := ⟨Ring.inverse _, Ring.inverse_mul_cancel _ u⟩
  have r : L.π i * (b - a) = 1 := by have := congrArg L.π hi; simpa only [map_mul, map_sub, hp.1, hq.1, map_one] using this
  refine ⟨i * (q.2 - p.2) * p.1 - p.2, -(i * (q.2 - p.2)), ?_, ?_, by ring, by linear_combination -(q.2 - p.2) * hi⟩
  · simp only [map_sub, map_mul, hp.1, hp.2, hq.2]; linear_combination (a + b) * a * r
  · simp only [map_neg, map_sub, map_mul, hp.2, hq.2]; linear_combination -(a + b) * r

/-- the affine function with the values 0, -1, 0 at three points -/
theorem three (L : Loc A) {p q s : A × A} {x y x' : ℝ} (hp : L.π p.1 = x ∧ L.π p.2 = x ^ 2) (hq : L.π q.1 = y ∧ L.π q.2 = y ^ 2) (hs : L.π s.1 = x' ∧ L.π s.2 = x' ^ 2) (h : x < y) (h' : y < x') :
    ∃ l₀ l₁ l₂ : A, L.π l₀ = x * x' / ((y - x) * (x' - y)) ∧ L.π l₁ = -(x + x') / ((y - x) * (x' - y)) ∧ L.π l₂ = 1 / ((y - x) * (x' - y)) ∧
      l₀ + l₁ * p.1 + l₂ * p.2 = 0 ∧ l₀ + l₁ * q.1 + l₂ * q.2 = -1 ∧ l₀ + l₁ * s.1 + l₂ * s.2 = 0 := by
  have n1 : y - x ≠ 0 := (sub_pos.2 h).ne'
  have n2 : x' - y ≠ 0 := (sub_pos.2 h').ne'
  have n3 : x' - x ≠ 0 := (sub_pos.2 (h.trans h')).ne'
  have rD : L.π ((q.1 - p.1) * (s.2 - p.2) - (q.2 - p.2) * (s.1 - p.1)) = (y - x) * (x' - x) * (x' - y) := by
    simp only [map_sub, map_mul, hp.1, hp.2, hq.1, hq.2, hs.1, hs.2]; ring
  have u : IsUnit ((q.1 - p.1) * (s.2 - p.2) - (q.2 - p.2) * (s.1 - p.1)) := L.unit (by rw [rD]; exact mul_ne_zero (mul_ne_zero n1 n3) n2)
  obtain ⟨i, hi⟩ : ∃ i, i * ((q.1 - p.1) * (s.2 - p.2) - (q.2 - p.2) * (s.1 - p.1)) = 1 := ⟨Ring.inverse _, Ring.inverse_mul_cancel _ u⟩
  have r : L.π i = 1 / ((y - x) * (x' - x) * (x' - y)) := by
    have := congrArg L.π hi
    rw [map_mul, rD, map_one] at this
    exact eq_one_div_of_mul_eq_one_left this
  refine ⟨i * (p.1 * (s.2 - p.2) - p.2 * (s.1 - p.1)), -(i * (s.2 - p.2)), i * (s.1 - p.1), ?_, ?_, ?_, by ring, by linear_combination -hi, by ring⟩
  all_goals simp only [map_neg, map_sub, map_mul, hp.1, hp.2, hs.1, hs.2, r]; field_simp
  all_goals ring

theorem alg_half : (2 : A) * algebraMap ℝ A (1 / 2) = 1 := by rw [← map_ofNat (algebraMap ℝ A) 2, ← map_mul]; norm_num

/-- the cap D'_y(j) over A -/
theorem cdom_lift (L : Loc A) {p q s : A × A} {x y x' : ℝ} (j : ℝ) (hp : L.π p.1 = x ∧ L.π p.2 = x ^ 2) (hq : L.π q.1 = y ∧ L.π q.2 = y ^ 2) (hs : L.π s.1 = x' ∧ L.π s.2 = x' ^ 2) (h : x < y) (h' : y < x') :
    ∃ E : Fin 5 → A, L.pv E = (eC x y x' j).vec ∧ ∀ z : ℝ, evA E p z = algebraMap ℝ A ((eC x y x' j).F x z) ∧ evA E q z = algebraMap ℝ A ((eC x y x' j).F y z) ∧ evA E s z = algebraMap ℝ A ((eC x y x' j).F x' z) := by
  have n1 : y - x ≠ 0 := (sub_pos.2 h).ne'
  have n2 : x' - y ≠ 0 := (sub_pos.2 h').ne'
  obtain ⟨l₀, l₁, l₂, r0, r1, r2, e1, e2, e3⟩ := three L hp hq hs h h'
  have ez : ∀ z : ℝ, algebraMap ℝ A (1 / 2 * (j * (j + 1))) + algebraMap ℝ A (-(2 * j + 1) / 2) * algebraMap ℝ A z + algebraMap ℝ A (1 / 2) * algebraMap ℝ A z ^ 2 = algebraMap ℝ A (1 / 2 * ((z - j) * (z - j - 1))) := fun z => by
    rw [← map_mul, ← map_pow, ← map_mul, ← map_add, ← map_add]; congr 1; ring
  have F1 : ∀ z, (eC x y x' j).F x z = 1 / 2 * ((z - j) * (z - j - 1)) := fun z => by simp only [eC, Ell.F]; field_simp; ring
  have F2 : ∀ z, (eC x y x' j).F y z = -1 + 1 / 2 * ((z - j) * (z - j - 1)) := fun z => by simp only [eC, Ell.F]; field_simp; ring
  have F3 : ∀ z, (eC x y x' j).F x' z = 1 / 2 * ((z - j) * (z - j - 1)) := fun z => by simp only [eC, Ell.F]; field_simp; ring
  refine ⟨![l₀ + algebraMap ℝ A (1 / 2 * (j * (j + 1))), l₁, l₂, algebraMap ℝ A (-(2 * j + 1) / 2), algebraMap ℝ A (1 / 2)], ?_, fun z => ⟨?_, ?_, ?_⟩⟩
  · ext k
    fin_cases k
    · show L.π (l₀ + algebraMap ℝ A (1 / 2 * (j * (j + 1)))) = 1 / ((y - x) * (x' - y)) * ((x + x') / 2) ^ 2 + 1 / 2 * (j + 1 / 2) ^ 2 - ((x' - x) ^ 2 / (4 * ((y - x) * (x' - y))) + 1 / 8)
      rw [map_add, r0, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]; field_simp; ring
    · show L.π l₁ = -2 * (1 / ((y - x) * (x' - y))) * ((x + x') / 2)
      rw [r1]; field_simp
    · exact r2
    · show L.π (algebraMap ℝ A (-(2 * j + 1) / 2)) = -2 * (1 / 2) * (j + 1 / 2)
      rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]; ring
    · show L.π (algebraMap ℝ A (1 / 2)) = 1 / 2
      rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  · rw [F1, ← ez]; simp only [evA, Matrix.cons_val]; linear_combination e1
  · rw [F2, map_add, ← ez, map_neg, map_one]; simp only [evA, Matrix.cons_val]; linear_combination e2
  · rw [F3, ← ez]; simp only [evA, Matrix.cons_val]; linear_combination e3

/-- a constant vector at a real point -/
theorem evA_alg (e : Fin 5 → ℝ) (x z : ℝ) : evA (fun k => algebraMap ℝ A (e k)) (ptA (algebraMap ℝ A x)) z = algebraMap ℝ A (ev e x z) := by
  simp only [evA, ptA, ev, map_add, map_mul, map_pow]

theorem ev_cap (w : Ell) (x z : ℝ) : ev w.vec x z = w.F x z := by simp only [ev, Ell.vec, Ell.F, Matrix.cons_val]; ring

end

/-! ## The rims of C₀ -/

section
variable {N1 M1 : ℕ} {Y : Finset ℝ}

theorem sq_int {x c : ℝ} {k : ℤ} (hc : ∃ m : ℤ, c + k = m) (h : (x - c) ^ 2 = (k : ℝ) ^ 2) (hc' : ∃ m : ℤ, c - k = m) : ∃ m : ℤ, x = m := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with e | e
  · obtain ⟨m, hm⟩ := hc; exact ⟨m, by linarith⟩
  · obtain ⟨m, hm⟩ := hc'; exact ⟨m, by linarith⟩

theorem eD_int {x : ℝ} {i j r : ℤ} (h : (eD i j).F x r = 0) : ∃ m : ℤ, x = m := by
  simp only [eD, Ell.F] at h
  have b : ((r - j : ℤ) : ℝ) ^ 2 ≤ 9 / 8 := by push_cast; nlinarith [sq_nonneg (x - (i + 1 / 2 : ℝ))]
  have b' : (r - j) ^ 2 ≤ 1 := by have : (((r - j) ^ 2 : ℤ) : ℝ) < 2 := by push_cast at b ⊢; linarith
                                  have : (r - j) ^ 2 < 2 := by exact_mod_cast this
                                  omega
  have c : r - j = 0 ∨ (r - j = 1 ∨ r - j = -1) := by have := abs_le_of_sq_le_sq (a := r - j) (b := 1) (by simpa using b') (by norm_num); have := abs_le.1 this; omega
  rcases c with c | c
  · have e : (r : ℝ) - j = 0 := by exact_mod_cast c
    rw [e] at h
    have : (x - (i + 1 / 2) - 3 / 2) * (x - (i + 1 / 2) + 3 / 2) = 0 := by linear_combination 2 * h
    rcases mul_eq_zero.1 this with q | q
    · exact ⟨i + 2, by push_cast; linarith⟩
    · exact ⟨i - 1, by push_cast; linarith⟩
  · have e : ((r : ℝ) - j) ^ 2 = 1 := by rcases c with c | c <;> [(have e : (r : ℝ) - j = 1 := by exact_mod_cast c); (have e : (r : ℝ) - j = -1 := by exact_mod_cast c)] <;> rw [e] <;> norm_num
    rw [e] at h
    have : (x - (i + 1 / 2) - 1 / 2) * (x - (i + 1 / 2) + 1 / 2) = 0 := by linear_combination 2 * h
    rcases mul_eq_zero.1 this with q | q
    · exact ⟨i + 1, by push_cast; linarith⟩
    · exact ⟨i, by linarith⟩

theorem eX_int {x : ℝ} {i j r : ℤ} (h : (eX i j).F x r = 0) : ∃ m : ℤ, x = m := by
  simp only [eX, Ell.F] at h
  have b : ((r - j : ℤ) : ℝ) ^ 2 ≤ 4 / 3 := by push_cast; nlinarith [sq_nonneg (x - (i : ℝ))]
  have b' : (r - j) ^ 2 ≤ 1 := by have : (((r - j) ^ 2 : ℤ) : ℝ) < 2 := by push_cast at b ⊢; linarith
                                  have : (r - j) ^ 2 < 2 := by exact_mod_cast this
                                  omega
  have c : r - j = 0 ∨ (r - j = 1 ∨ r - j = -1) := by have := abs_le_of_sq_le_sq (a := r - j) (b := 1) (by simpa using b') (by norm_num); have := abs_le.1 this; omega
  rcases c with c | c
  · have e : (r : ℝ) - j = 0 := by exact_mod_cast c
    rw [e] at h
    have : (x - i - 2) * (x - i + 2) = 0 := by linear_combination 3 * h
    rcases mul_eq_zero.1 this with q | q
    · exact ⟨i + 2, by push_cast; linarith⟩
    · exact ⟨i - 2, by push_cast; linarith⟩
  · have e : ((r : ℝ) - j) ^ 2 = 1 := by rcases c with c | c <;> [(have e : (r : ℝ) - j = 1 := by exact_mod_cast c); (have e : (r : ℝ) - j = -1 := by exact_mod_cast c)] <;> rw [e] <;> norm_num
    rw [e] at h
    have : (x - i - 1) * (x - i + 1) = 0 := by linear_combination 3 * h
    rcases mul_eq_zero.1 this with q | q
    · exact ⟨i + 1, by push_cast; linarith⟩
    · exact ⟨i - 1, by push_cast; linarith⟩

/-- the rim cells of the caps of C₀ other than D'_x are in integer columns -/
theorem rim_int (hg : PT4.Arith.Good N1 Y) {d : Ix0} (hd : ∀ u s, d ≠ .cdom u s) {x : ℝ} (hx : x ∈ Y) {r : ℕ} (h : (cap0 N1 M1 Y d).F x (row r) = 0) : False := by
  obtain ⟨-, b, ni⟩ := hg x hx
  have no : (∃ m : ℤ, x = m) → False := fun ⟨m, hm⟩ => ni m hm
  have big : ∀ {q : ℕ}, N1 + 1 ≤ q → (N1 : ℝ) + 1 ≤ q := fun h => by exact_mod_cast h
  cases d with
  | rdom j s =>
    exact no (eD_int (i := ((PR N1 M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2) : ℕ) : ℤ)) (j := (j : ℤ)) (r := (r : ℤ)) (by rw [Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]; exact h))
  | rD j =>
    have := PR_spec N1 M1 j
    have B : (N1 : ℝ) + 15 ≤ ((PR N1 M1 j + 15 + 3 * (j % 3) : ℕ) : ℝ) := by exact_mod_cast (by omega : N1 + 15 ≤ PR N1 M1 j + 15 + 3 * (j % 3))
    simp only [cap0, eD', Ell.F] at h
    generalize ((PR N1 M1 j + 15 + 3 * (j % 3) : ℕ) : ℝ) = c at h B
    nlinarith [sq_nonneg (row r - (j + 1 / 2 : ℝ))]
  | rX j =>
    have := PR_spec N1 M1 j
    have B : (N1 : ℝ) + 24 ≤ ((PR N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℝ) := by exact_mod_cast (by omega : N1 + 24 ≤ PR N1 M1 j + 24 + 3 * (j % 4))
    simp only [cap0, eX', Ell.F] at h
    generalize ((PR N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℝ) = c at h B
    nlinarith [sq_nonneg (row r - (j : ℝ))]
  | cdom u s => exact hd u s rfl
  | cD i =>
    exact no (eD_int (i := (i : ℤ)) (j := ((PC N1 M1 i + 15 + 3 * (i % 3) : ℕ) : ℤ)) (r := (r : ℤ)) (by rw [Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]; exact h))
  | cX i =>
    exact no (eX_int (i := (i : ℤ)) (j := ((PC N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℤ)) (r := (r : ℤ)) (by rw [Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]; exact h))
  | L1 => simp only [cap0, Ell.F] at h; nlinarith [sq_nonneg (row r - (M1 + 45 : ℝ))]
  | L2 => simp only [cap0, Ell.F] at h; nlinarith [sq_nonneg (row r - (M1 + 45 : ℝ))]
  | L3 => simp only [cap0, Ell.F] at h; nlinarith [sq_nonneg (row r - (M1 + 56 : ℝ))]

/-- the rim cells of D'_x are in the three columns -/
theorem rim_cdom (hg : PT4.Arith.Good N1 Y) {u : ℕ} {s : Fin 3} (hu : (Ix0.cdom u s).Ok N1 M1 Y.card) {t r : ℕ} (ht : t < nn N1 Y) (h : (cap0 N1 M1 Y (.cdom u s)).F (col N1 Y t) (row r) = 0) :
    t = u - 1 ∨ t = u ∨ t = u + 1 := by
  simp only [Ix0.Ok] at hu
  have u1 : u + 1 < nn N1 Y := by simp only [nn]; omega
  have m := @col_mono N1 Y hg
  have k1 := sub_pos.2 (m (show u - 1 < u by omega) (by omega))
  have k2 := sub_pos.2 (m (show u < u + 1 by omega) u1)
  simp only [cap0, eC, Ell.F] at h
  generalize (PC (N1 + Y.card) M1 u + 1 + 4 * (s : ℕ) + 2 * (u % 2) : ℕ) = j at h
  have K := mul_pos k1 k2
  have ge : (0 : ℝ) ≤ (row r - j) * (row r - j - 1) := by
    simp only [row]
    rcases le_or_gt r j with q | q
    · have : (r : ℝ) ≤ j := by exact_mod_cast q
      nlinarith
    · have : (j : ℝ) + 1 ≤ r := by exact_mod_cast q
      nlinarith
  have e : (col N1 Y t - col N1 Y (u - 1)) * (col N1 Y t - col N1 Y (u + 1)) = -((col N1 Y u - col N1 Y (u - 1)) * (col N1 Y (u + 1) - col N1 Y u)) * (1 / 2 * ((row r - j) * (row r - j - 1))) := by
    field_simp at h; linear_combination h / 256
  have le : (col N1 Y t - col N1 Y (u - 1)) * (col N1 Y t - col N1 Y (u + 1)) ≤ 0 := by rw [e]; nlinarith [mul_nonneg K.le ge]
  by_contra no
  rcases lt_trichotomy t u with q | q | q
  · have a := sub_neg.2 (m (show t < u - 1 by omega) (by omega))
    have a' := sub_neg.2 (m (show t < u + 1 by omega) u1)
    linarith [mul_pos_of_neg_of_neg a a']
  · exact no (Or.inr (Or.inl q))
  · have a := sub_pos.2 (m (show u - 1 < t by omega) ht)
    have a' := sub_pos.2 (m (show u + 1 < t by omega) ht)
    linarith [mul_pos a a']

end

end PT4.LocSys
