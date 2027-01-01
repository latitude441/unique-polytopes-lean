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
A polygon a with the integer columns at (m, m^2) that satisfies the cap conditions of the system s is the list of columns (x, x^2) of the system s' for some s' <= K.
Let A(y) be the point of the column with the code y. A chord cap [y1,y2|y3,y4] gives a form f(A) + g(row) that is 0 at the cells (y1,T), (y2,T), (y3,T+1), (y4,T+1) and not 0 at some valid cell of the row T; so f is not constant and the vectors A(y2) - A(y1), A(y4) - A(y3) are parallel (`cross`). Home caps: with R = (u,v) = A(2P+1) and R' = (u',v') = A(2P+9) the three conditions for m = P-1, P, P+1 are the values of one quadratic polynomial in m at three places; its coefficients give u' = u + 4, v' = v + 8u + 16, v = u^2 (`home`). Copy caps: two conditions give A(2P+25) = pt(u+12), A(2P+57) = pt(u+28) (`copy`). S cap: the form is a multiple of 323 x^2 - 371 x + 98 at the row Q, x = u - P, and the multiple is not 0; so x = 7/17 or x = 14/19. Relation caps: A(2(P-20)+1) = pt(P - 20 + 2x_j - x_(j+1)) (`relat`). If x_j = 14/19 and x_(j+1) = 7/17 this is the point of P - 19 + 20/323; the side of the polygon from the column P - 20 to this column then has the columns P - 21 and P - 19 on different sides, against `Poly`. So the list x_0, .., x_(K-1) is alpha^s' beta^(K-s') (`word`).

=== STATEMENTS
* solve : Planar columns that satisfy the polygon condition and the cap conditions of the system are the columns (x, x^2) of the system with the number s' for some s' <= K.
* word : a list of alpha and beta without the pair (beta, alpha)
* name : The columns of the name j
-/

/-! # Classes: planar

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith

namespace PT4.Cls

/-! ## 1. Algebra -/
theorem cross {f g : Fin 3 → ℝ} {p1 p2 p3 p4 p0 b b' : ℝ × ℝ} (h1 : PT4.Arith.aff f p1 + PT4.Arith.aff g b = 0) (h2 : PT4.Arith.aff f p2 + PT4.Arith.aff g b = 0)
    (h3 : PT4.Arith.aff f p3 + PT4.Arith.aff g b' = 0) (h4 : PT4.Arith.aff f p4 + PT4.Arith.aff g b' = 0) (h0 : PT4.Arith.aff f p0 + PT4.Arith.aff g b ≠ 0) :
    (p2.1 - p1.1) * (p4.2 - p3.2) - (p2.2 - p1.2) * (p4.1 - p3.1) = 0 := by
  by_contra k
  simp only [PT4.Arith.aff] at h1 h2 h3 h4 h0
  have a : f 1 * (p2.1 - p1.1) + f 2 * (p2.2 - p1.2) = 0 := by linear_combination h2 - h1
  have b : f 1 * (p4.1 - p3.1) + f 2 * (p4.2 - p3.2) = 0 := by linear_combination h4 - h3
  have f1 : f 1 = 0 := (mul_eq_zero.1 (show f 1 * ((p2.1 - p1.1) * (p4.2 - p3.2) - (p2.2 - p1.2) * (p4.1 - p3.1)) = 0 by linear_combination (p4.2 - p3.2) * a - (p2.2 - p1.2) * b)).resolve_right k
  have f2 : f 2 = 0 := (mul_eq_zero.1 (show f 2 * ((p2.1 - p1.1) * (p4.2 - p3.2) - (p2.2 - p1.2) * (p4.1 - p3.1)) = 0 by linear_combination (p2.1 - p1.1) * b - (p4.1 - p3.1) * a)).resolve_right k
  rw [f1, f2] at h1 h0
  exact h0 (by linear_combination h1)

theorem home {P u v u' v' : ℝ} (h1 : (u' - (P - 5)) * (v - (P - 1) ^ 2) - (v' - (P - 5) ^ 2) * (u - (P - 1)) = 0) (h2 : (u' - (P - 4)) * (v - P ^ 2) - (v' - (P - 4) ^ 2) * (u - P) = 0)
    (h3 : (u' - (P - 3)) * ((P + 1) ^ 2 - v) - (v' - (P - 3) ^ 2) * ((P + 1) - u) = 0) : u' = u + 4 ∧ v' = (u + 4) ^ 2 ∧ v = u ^ 2 := by
  have a : u' = u + 4 := by linear_combination (h3 - h1) / 2 + h2
  subst a
  have b : v' = v + 8 * u + 16 := by linear_combination -(h3 + h1) / 2
  subst b
  have c : v = u ^ 2 := by linear_combination h2 / 8
  exact ⟨rfl, by rw [c]; ring, c⟩

theorem copy {u U V i D : ℝ} (h1 : ((i + D) - u) * (V - i ^ 2) - ((i + D) ^ 2 - u ^ 2) * (U - i) = 0) (h2 : ((i + 1 + D) - u) * (V - (i + 1) ^ 2) - ((i + 1 + D) ^ 2 - u ^ 2) * (U - (i + 1)) = 0)
    (n1 : i + D - u ≠ 0) (n2 : i + 1 + D - u ≠ 0) : U = u + D ∧ V = (u + D) ^ 2 := by
  have a : V - i ^ 2 - (i + D + u) * (U - i) = 0 := (mul_eq_zero.1 (show (i + D - u) * (V - i ^ 2 - (i + D + u) * (U - i)) = 0 by linear_combination h1)).resolve_left n1
  have b : V - (i + 1) ^ 2 - (i + 1 + D + u) * (U - (i + 1)) = 0 := (mul_eq_zero.1 (show (i + 1 + D - u) * (V - (i + 1) ^ 2 - (i + 1 + D + u) * (U - (i + 1))) = 0 by linear_combination h2)).resolve_left n2
  have c : U = u + D := by linear_combination a - b
  exact ⟨c, by rw [c] at a; linear_combination a⟩

theorem relat {u u' w z : ℝ} (h1 : (u' - w) * ((u + 12) ^ 2 - (u + 4) ^ 2) - (u' ^ 2 - z) * ((u + 12) - (u + 4)) = 0)
    (h2 : ((u' + 12) - w) * ((u + 28) ^ 2 - u ^ 2) - ((u' + 12) ^ 2 - z) * ((u + 28) - u) = 0) : w = 2 * u + 16 - u' ∧ z = w ^ 2 := by
  have a : w = 2 * u + 16 - u' := by linear_combination h1 / 96 - h2 / 336
  exact ⟨a, by rw [a] at h1 ⊢; linear_combination h1 / 8⟩

/-- a list of alpha and beta without the pair (beta, alpha) -/
theorem word (x : ℕ → ℝ) : ∀ K : ℕ, (∀ j < K, x j = 7 / 17 ∨ x j = 14 / 19) → (∀ j, j + 1 < K → ¬ (x j = 14 / 19 ∧ x (j + 1) = 7 / 17)) → ∃ s : ℕ, s ≤ K ∧ ∀ j : ℕ, j < K → x j = tv s j := by
  intro K
  induction K with
  | zero => intro _ _; exact ⟨0, le_refl _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ K ih =>
    intro h1 h2
    obtain ⟨s, hs, k⟩ := ih (fun j hj => h1 j (by omega)) (fun j hj => h2 j (by omega))
    rcases h1 K (by omega) with e | e
    · have hK : s = K := by
        by_contra ne
        have q := k (K - 1) (by omega)
        unfold tv at q
        rw [ite_eq_right (by omega)] at q
        exact h2 (K - 1) (by omega) ⟨q, by rw [show K - 1 + 1 = K by omega]; exact e⟩
      refine ⟨K + 1, le_refl _, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j K with a | a
      · rw [k j a]; unfold tv; rw [ite_eq_left (by omega), ite_eq_left (by push_cast; omega)]
      · have : j = K := by omega
        rw [this, e]; unfold tv; rw [ite_eq_left (by push_cast; omega)]
    · refine ⟨s, by omega, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j K with a | a
      · exact k j a
      · have : j = K := by omega
        rw [this, e]; unfold tv; rw [ite_eq_right (by omega)]

/-! ## 2. The conditions in codes -/
/-- the points of the columns, by codes -/
structure Pcd (K N : ℕ) (A : ℤ → ℝ × ℝ) : Prop where
  ev : ∀ m : ℕ, m ≤ 36 * K + 100 + N + 100 → A (2 * m) = pt m
  crs : ∀ c : Ic K, c.1.2 ≠ .s → ((A (2 * pj c.1.1 + c.1.2.o2)).1 - (A (2 * pj c.1.1 + c.1.2.o1)).1) * ((A (2 * pj c.1.1 + c.1.2.o4)).2 - (A (2 * pj c.1.1 + c.1.2.o3)).2)
    - ((A (2 * pj c.1.1 + c.1.2.o2)).2 - (A (2 * pj c.1.1 + c.1.2.o1)).2) * ((A (2 * pj c.1.1 + c.1.2.o4)).1 - (A (2 * pj c.1.1 + c.1.2.o3)).1) = 0
  scp : ∀ j < K, ∀ x : ℝ, A (2 * pj j + 1) = pt (pj j + x) → 323 * x ^ 2 - 371 * x + 98 = 0
  ord : ∀ p ∈ SS K, ∃ u v w : ℝ, u + v * (A (2 * (p : ℤ))).1 + w * (A (2 * (p : ℤ))).2 = 0 ∧ u + v * (A (2 * (p : ℤ) + 1)).1 + w * (A (2 * (p : ℤ) + 1)).2 = 0 ∧
    0 < u + v * (A (2 * (p : ℤ) - 2)).1 + w * (A (2 * (p : ℤ) - 2)).2 ∧ 0 < u + v * (A (2 * (p : ℤ) + 2)).1 + w * (A (2 * (p : ℤ) + 2)).2

section

variable {K N : ℕ} {A : ℤ → ℝ × ℝ}

theorem Pcd.ev' (h : Pcd K N A) {j : ℕ} (hj : j < K) (o m : ℤ) (ho : o = 2 * m) (h1 : -27 ≤ m) (h2 : m ≤ 60) : A (2 * pj j + o) = pt (pj j + m) := by
  subst ho
  have := h.ev (27 + 36 * (j : ℤ) + m).toNat (by omega)
  have e : (((27 + 36 * (j : ℤ) + m).toNat : ℕ) : ℤ) = 27 + 36 * (j : ℤ) + m := by omega
  rw [show 2 * pj j + 2 * m = 2 * ((27 + 36 * (j : ℤ) + m).toNat : ℤ) by rw [e]; unfold pj; ring, this]
  congr 1
  have e' : (((27 + 36 * (j : ℤ) + m).toNat : ℕ) : ℝ) = ((27 + 36 * (j : ℤ) + m : ℤ) : ℝ) := by exact_mod_cast e
  rw [e']; unfold pj; push_cast; ring

/-- the columns of the name j -/
theorem Pcd.name (h : Pcd K N A) {j : ℕ} (hj : j < K) : ∃ x : ℝ, (x = 7 / 17 ∨ x = 14 / 19) ∧ A (2 * pj j + 1) = pt (pj j + x) ∧ A (2 * pj j + 9) = pt (pj j + 4 + x) ∧
    A (2 * pj j + 25) = pt (pj j + 12 + x) ∧ A (2 * pj j + 57) = pt (pj j + 28 + x) := by
  have E := fun o m ho h1 h2 => h.ev' hj o m ho h1 h2
  have a1 := h.crs ⟨(⟨j, hj⟩, .a1), fun q => q.elim⟩ (by simp)
  have a2 := h.crs ⟨(⟨j, hj⟩, .a2), fun q => q.elim⟩ (by simp)
  have a3 := h.crs ⟨(⟨j, hj⟩, .a3), fun q => q.elim⟩ (by simp)
  have b1 := h.crs ⟨(⟨j, hj⟩, .b1), fun q => q.elim⟩ (by simp)
  have b2 := h.crs ⟨(⟨j, hj⟩, .b2), fun q => q.elim⟩ (by simp)
  have d1 := h.crs ⟨(⟨j, hj⟩, .d1), fun q => q.elim⟩ (by simp)
  have d2 := h.crs ⟨(⟨j, hj⟩, .d2), fun q => q.elim⟩ (by simp)
  simp only [Kd.o1, Kd.o2, Kd.o3, Kd.o4] at a1 a2 a3 b1 b2 d1 d2
  rw [E (-10) (-5) (by norm_num) (by norm_num) (by norm_num), E (-2) (-1) (by norm_num) (by norm_num) (by norm_num)] at a1
  rw [E (-8) (-4) (by norm_num) (by norm_num) (by norm_num), E 0 0 (by norm_num) (by norm_num) (by norm_num)] at a2
  rw [E (-6) (-3) (by norm_num) (by norm_num) (by norm_num), E 2 1 (by norm_num) (by norm_num) (by norm_num)] at a3
  simp only [pt] at a1 a2 a3
  push_cast at a1 a2 a3
  obtain ⟨r1, r2, r3⟩ := home (P := pj j) (u := (A (2 * pj j + 1)).1) (v := (A (2 * pj j + 1)).2) (u' := (A (2 * pj j + 9)).1) (v' := (A (2 * pj j + 9)).2) (by linear_combination a1) (by linear_combination a2) (by linear_combination a3)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, (A (2 * pj j + 1)).1 = pj j + x := ⟨(A (2 * pj j + 1)).1 - pj j, by ring⟩
  have A1 : A (2 * pj j + 1) = pt (pj j + x) := Prod.ext hx (by rw [r3, hx]; rfl)
  have A9 : A (2 * pj j + 9) = pt (pj j + 4 + x) := Prod.ext (by rw [r1, hx]; simp only [pt]; ring) (by rw [r2, hx]; simp only [pt]; ring)
  have root := h.scp j hj x A1
  have hx2 : x = 7 / 17 ∨ x = 14 / 19 := by
    have : (17 * x - 7) * (19 * x - 14) = 0 := by linear_combination root
    rcases mul_eq_zero.1 this with q | q
    · left; linarith
    · right; linarith
  have bd : 0 < x ∧ x < 1 := by rcases hx2 with q | q <;> rw [q] <;> norm_num
  rw [E 36 18 (by norm_num) (by norm_num) (by norm_num), E 12 6 (by norm_num) (by norm_num) (by norm_num), A1] at b1
  rw [E 38 19 (by norm_num) (by norm_num) (by norm_num), E 14 7 (by norm_num) (by norm_num) (by norm_num), A1] at b2
  rw [E 84 42 (by norm_num) (by norm_num) (by norm_num), E 28 14 (by norm_num) (by norm_num) (by norm_num), A1] at d1
  rw [E 86 43 (by norm_num) (by norm_num) (by norm_num), E 30 15 (by norm_num) (by norm_num) (by norm_num), A1] at d2
  simp only [pt] at b1 b2 d1 d2
  push_cast at b1 b2 d1 d2
  obtain ⟨p1, p2⟩ := copy (u := pj j + x) (U := (A (2 * pj j + 25)).1) (V := (A (2 * pj j + 25)).2) (i := pj j + 6) (D := 12) (by linear_combination b1) (by linear_combination b2) (by intro q; linarith) (by intro q; linarith)
  obtain ⟨q1, q2⟩ := copy (u := pj j + x) (U := (A (2 * pj j + 57)).1) (V := (A (2 * pj j + 57)).2) (i := pj j + 14) (D := 28) (by linear_combination d1) (by linear_combination d2) (by intro q; linarith) (by intro q; linarith)
  exact ⟨x, hx2, A1, A9, Prod.ext (by rw [p1]; simp only [pt]; ring) (by rw [p2]; simp only [pt]; ring), Prod.ext (by rw [q1]; simp only [pt]; ring) (by rw [q2]; simp only [pt]; ring)⟩

/-- the column of the relation -/
theorem Pcd.rela (h : Pcd K N A) {j : ℕ} (hj : j + 1 < K) {x x' : ℝ} (h1 : A (2 * pj j + 1) = pt (pj j + x)) (h9 : A (2 * pj j + 9) = pt (pj j + 4 + x)) (h25 : A (2 * pj j + 25) = pt (pj j + 12 + x))
    (h57 : A (2 * pj j + 57) = pt (pj j + 28 + x)) (h1' : A (2 * pj (j + 1) + 1) = pt (pj (j + 1) + x')) (h25' : A (2 * pj (j + 1) + 25) = pt (pj (j + 1) + 12 + x')) :
    A (2 * pj j + -39) = pt (pj j - 20 + (2 * x - x')) := by
  have e1 := h.crs ⟨(⟨j, by omega⟩, .e1), fun _ => hj⟩ (by simp)
  have e2 := h.crs ⟨(⟨j, by omega⟩, .e2), fun _ => hj⟩ (by simp)
  simp only [Kd.o1, Kd.o2, Kd.o3, Kd.o4] at e1 e2
  have P' : (pj (j + 1) : ℝ) = pj j + 36 := by unfold pj; push_cast; ring
  rw [show 2 * pj j + 73 = 2 * pj (j + 1) + 1 by unfold pj; push_cast; ring, h1', h9, h25, P'] at e1
  rw [show 2 * pj j + 97 = 2 * pj (j + 1) + 25 by unfold pj; push_cast; ring, h25', h1, h57, P'] at e2
  simp only [pt] at e1 e2
  obtain ⟨p, q⟩ := relat (u := pj j + x) (u' := pj j + 36 + x') (w := (A (2 * pj j + -39)).1) (z := (A (2 * pj j + -39)).2) (by linear_combination e1) (by linear_combination e2)
  exact Prod.ext (by rw [p]; simp only [pt]; ring) (by rw [q, p]; simp only [pt]; ring)

/-- THE SOLUTIONS -/
theorem Pcd.solve (h : Pcd K N A) : ∃ s : ℕ, s ≤ K ∧ ∀ p ∈ SS K, A (2 * (p : ℤ) + 1) = pt (vl (frs s) (2 * (p : ℤ) + 1)) := by
  have nm := fun j (hj : j < K) => h.name hj
  choose! x hx using nm
  obtain ⟨s, hs, hw⟩ := word x K (fun j hj => (hx j hj).1) (by
    rintro j hj ⟨e, e'⟩
    obtain ⟨-, a1, a9, a25, a57⟩ := hx j (by omega)
    obtain ⟨-, b1, -, b25, -⟩ := hx (j + 1) hj
    have W := h.rela hj a1 a9 a25 a57 b1 b25
    rw [e, e'] at W
    have hp : 7 + 36 * j ∈ SS K := mem_SS.2 ⟨j, by omega, by omega⟩
    obtain ⟨u, v, w, k1, k2, k3, k4⟩ := h.ord _ hp
    have c1 : 2 * ((7 + 36 * j : ℕ) : ℤ) = 2 * pj j + -40 := by unfold pj; push_cast; ring
    rw [c1] at k1 k2 k3 k4
    rw [h.ev' (j := j) (by omega) (-40) (-20) (by norm_num) (by norm_num) (by norm_num)] at k1
    rw [show 2 * pj j + -40 + 1 = 2 * pj j + -39 by ring, W] at k2
    rw [show 2 * pj j + -40 - 2 = 2 * pj j + -42 by ring, h.ev' (j := j) (by omega) (-42) (-21) (by norm_num) (by norm_num) (by norm_num)] at k3
    rw [show 2 * pj j + -40 + 2 = 2 * pj j + -38 by ring, h.ev' (j := j) (by omega) (-38) (-19) (by norm_num) (by norm_num) (by norm_num)] at k4
    simp only [pt] at k1 k2 k3 k4
    push_cast at k1 k2 k3 k4
    -- the form is w (X - (P-20)) (X - (P-20) - 343/323)
    have v0 : v = -w * (2 * (pj j - 20) + 343 / 323) := by linear_combination (323 / 343) * (k2 - k1)
    have w1 : 0 < w := by rw [v0] at k1 k3; nlinarith
    rw [v0] at k1 k4
    nlinarith)
  refine ⟨s, hs, fun p hp => ?_⟩
  obtain ⟨j, hj, hp'⟩ := mem_SS.1 hp
  obtain ⟨-, a1, a9, a25, a57⟩ := hx j hj
  have xs := hw j hj
  rcases hp' with e | e | e | e | ⟨e, hj'⟩
  · rw [show 2 * (p : ℤ) + 1 = 2 * pj j + 1 by unfold pj; omega, a1, V1, xs]
  · rw [show 2 * (p : ℤ) + 1 = 2 * pj j + 9 by unfold pj; omega, a9, V9, xs]
  · rw [show 2 * (p : ℤ) + 1 = 2 * pj j + 25 by unfold pj; omega, a25, V25, xs]
  · rw [show 2 * (p : ℤ) + 1 = 2 * pj j + 57 by unfold pj; omega, a57, V57, xs]
  · obtain ⟨-, b1, -, b25, -⟩ := hx (j + 1) hj'
    have xs' := hw (j + 1) hj'
    rw [show 2 * (p : ℤ) + 1 = 2 * pj j + -39 by unfold pj; omega, h.rela hj' a1 a9 a25 a57 b1 b25, Vm, xs, xs']; push_cast; rfl

end

end PT4.Cls
