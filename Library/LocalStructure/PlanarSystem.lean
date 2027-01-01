/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.FromSolutions
public import Library.LocalStructure.Helpers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE PLANAR STEPS OVER A. Planar points a t over A for the columns of a step system, with the integer columns at (k, k^2) and with a vector W i over A for each cap whose form is 0 at the rim cells, give an A-point z of the step system, and each column is the point (p + z, (p + z)^2) of its name.
HAND PROOF. A is a commutative ℝ-algebra with residue map π onto ℝ, such that each element with residue ≠ 0 is a unit (`Loc.unit` of `Library/LocalStructure/TestRings.lean`). The coefficient W 2 of x^2 in the form of a cap has a residue > 0, so it is a unit.
(1) `crossA`: the form of a chord cap is 0 at (p1, r), (p2, r), (p3, r'), (p4, r'); the two differences give W 2 * det(p2 - p1, p4 - p3) = 0, so the determinant is 0.
(2) `sq_algA`: the five rim values of a square cap give 10 (W 3 + 2 T W 4) = 0, (14+w)(W 1 + W 2 (2E + 14 + w)) = 0 with units 10, 14 + w, and then W 2 ((2+u)^2 + (-2+m)^2 - (14+w)(u+m)) = 0.
(3) `homeA`, `copyA`: the real identities, with the factors 2, 8 and i + D - u, i + 1 + D - u, which are units.
(4) `um_A`: u + m = 2/3 is a consequence of the real sums in the box (0,1), so by the transfer `Library/LocalStructure/Vanishing.lean` (used for the system without square steps) it holds over A for each solution of the sums.
(5) `solveA`: homes give z i, copies give all columns, the sum cap gives (28 + g - z_c)(4 + z_b - z_a)(z_a + z_b - z_c - g) = 0 with two unit factors, the square cap gives (2+u)^2 + (-2+m)^2 = (14+w) 2/3.
(6) `planarA`: each code of a column belongs to one column t; the rim cells of a cap are valid cells.
FIDELITY. For every pattern D of `Library/Universal/Caps.lean` with numbers `Val`, resp. for each layout of a step system E.Ok at each solution x0; for every A with a Loc structure. The order of the polygon is not used: the residues are given.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
Take planar points over A for the columns of a good step system near the given numbers, with the integer columns at (k, k^2), and one vector over A for each cap whose form is 0 at the rim cells. Then there is an A-point z of the step system, and each column is the point (p + z_i, (p + z_i)^2) of its name (`solveA`, `planarA`).
-/

/-! # Local structure: planar system

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.LocSb

export PT4.Gf (Dat)

export PT4.Red (T)

end PT4.LocSb

open Module MvPolynomial PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch
namespace PT4.LocSb

section

variable {A : Type} [CommRing A] [Algebra ℝ A]
/-- the point (x, x^2) over A -/
def ptA (x : A) : A × A := (x, x ^ 2)

/-- the value of the vector W at the cell (p, (r, r^2)) -/
def cv (p : A × A) (r : A) (W : Fin 5 → A) : A := W 0 + p.1 * W 1 + p.2 * W 2 + r * W 3 + r ^ 2 * W 4

theorem cv_dot (p : A × A) (r : A) (W : Fin 5 → A) : ![1, p.1, p.2, r, r ^ 2] ⬝ᵥ W = cv p r W := by
  simp [dotProduct, Fin.sum_univ_five, cv]

theorem nat_unit (L : Loc A) (n : ℕ) (h : n ≠ 0) : IsUnit (n : A) := L.unit (by rw [map_natCast]; exact_mod_cast h)

/-- CROSS RULE OVER A: two chords in level lines of one form are parallel -/
theorem crossA {W : Fin 5 → A} (hu : IsUnit (W 2)) {p1 p2 p3 p4 : A × A} {r r' : A} (h1 : cv p1 r W = 0) (h2 : cv p2 r W = 0) (h3 : cv p3 r' W = 0) (h4 : cv p4 r' W = 0) :
    (p2.1 - p1.1) * (p4.2 - p3.2) - (p2.2 - p1.2) * (p4.1 - p3.1) = 0 := by
  unfold cv at *
  refine hu.mul_right_eq_zero.1 ?_
  linear_combination (p2.1 - p1.1) * (h4 - h3) - (p4.1 - p3.1) * (h2 - h1)

/-- SQUARE RULE OVER A -/
theorem sq_algA (L : Loc A) {W : Fin 5 → A} (hu : IsUnit (W 2)) {E T u m w : A} (hq : IsUnit (14 + w))
    (r1 : cv (ptA E) (T + 5) W = 0) (r2 : cv (ptA E) (T - 5) W = 0) (r3 : cv (ptA (E + (14 + w))) (T + 5) W = 0) (r4 : cv (ptA (E + (2 + u))) (T + 7) W = 0)
    (r5 : cv (ptA (E + (-2 + m))) (T + 1) W = 0) : (2 + u) ^ 2 + (-2 + m) ^ 2 = (14 + w) * (u + m) := by
  simp only [cv, ptA] at *
  have u10 : IsUnit (10 : A) := by simpa using nat_unit L 10 (by norm_num)
  have g1 : W 3 + 2 * T * W 4 = 0 := u10.mul_right_eq_zero.1 (by linear_combination r1 - r2)
  have f1 : W 1 + W 2 * (2 * E + (14 + w)) = 0 := hq.mul_right_eq_zero.1 (by linear_combination r3 - r1)
  refine sub_eq_zero.1 (hu.mul_right_eq_zero.1 ?_)
  linear_combination r4 + r5 - 2 * r1 + 2 * g1 - (u + m) * f1

/-- HOME CAPS OVER A -/
theorem homeA (L : Loc A) {P u v u' v' : A} (h1 : (u' - (P - 5)) * (v - (P - 1) ^ 2) - (v' - (P - 5) ^ 2) * (u - (P - 1)) = 0) (h2 : (u' - (P - 4)) * (v - P ^ 2) - (v' - (P - 4) ^ 2) * (u - P) = 0)
    (h3 : (u' - (P - 3)) * ((P + 1) ^ 2 - v) - (v' - (P - 3) ^ 2) * ((P + 1) - u) = 0) : u' = u + 4 ∧ v' = (u + 4) ^ 2 ∧ v = u ^ 2 := by
  have u2 : IsUnit (2 : A) := two_unit L
  have u8 : IsUnit (8 : A) := by simpa using nat_unit L 8 (by norm_num)
  have a : u' = u + 4 := sub_eq_zero.1 (u2.mul_right_eq_zero.1 (by linear_combination (h3 - h1) + 2 * h2))
  subst a
  have b : v' = v + 8 * u + 16 := sub_eq_zero.1 (u2.mul_right_eq_zero.1 (by linear_combination -(h3 + h1)))
  subst b
  have c : v = u ^ 2 := sub_eq_zero.1 (u8.mul_right_eq_zero.1 (by linear_combination h2))
  exact ⟨rfl, by rw [c]; ring, c⟩

/-- COPY CAPS OVER A -/
theorem copyA {u U V i D : A} (h1 : ((i + D) - u) * (V - i ^ 2) - ((i + D) ^ 2 - u ^ 2) * (U - i) = 0) (h2 : ((i + 1 + D) - u) * (V - (i + 1) ^ 2) - ((i + 1 + D) ^ 2 - u ^ 2) * (U - (i + 1)) = 0)
    (n1 : IsUnit (i + D - u)) (n2 : IsUnit (i + 1 + D - u)) : U = u + D ∧ V = (u + D) ^ 2 := by
  have a : V - i ^ 2 - (i + D + u) * (U - i) = 0 := n1.mul_right_eq_zero.1 (by linear_combination h1)
  have b : V - (i + 1) ^ 2 - (i + 1 + D + u) * (U - (i + 1)) = 0 := n2.mul_right_eq_zero.1 (by linear_combination h2)
  have c : U = u + D := by linear_combination a - b
  exact ⟨c, by rw [c] at a; linear_combination a⟩

/-! ## The points of the columns, by codes -/

/-- planar points over A for the codes of the columns -/
structure PA (L : Loc A) {Q R : Type} (D : Dat Q R) (fr : ℤ → ℝ) (P : ℤ → A × A) : Prop where
  ev : ∀ m : ℕ, m ≤ D.N1 + 100 → P (2 * m) = ptA (m : A)
  res : ∀ y, Cd D.N1 D.S y → L.π (P y).1 = vl fr y
  crs : ∀ q, ((P (D.o2 q)).1 - (P (D.o1 q)).1) * ((P (D.o4 q)).2 - (P (D.o3 q)).2) - ((P (D.o2 q)).2 - (P (D.o1 q)).2) * ((P (D.o4 q)).1 - (P (D.o3 q)).1) = 0
  sq : ∀ r, ∀ u m w : A, P (2 * D.e r + 5) = ptA ((D.e r : A) + (2 + u)) → P (2 * D.e r + -3) = ptA ((D.e r : A) + (-2 + m)) → P (2 * D.e r + 29) = ptA ((D.e r : A) + (14 + w)) → IsUnit (14 + w) →
    (2 + u) ^ 2 + (-2 + m) ^ 2 = (14 + w) * (u + m)

theorem PA.evz {L : Loc A} {Q R : Type} {D : Dat Q R} {fr : ℤ → ℝ} {P : ℤ → A × A} (h : PA L D fr P) (m : ℤ) (h1 : 0 ≤ m) (h2 : m ≤ D.N1 + 100) : P (2 * m) = ptA (m : A) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  rw [h.ev k (by omega)]; simp

section

variable {Q R : Type} {D : Dat Q R} {fr : ℤ → ℝ} {L : Loc A}
/-- FROM THE COLUMNS AND THE CAPS TO THE POINTS BY CODES -/
theorem planarA (O : D.Ok) (V : D.Val fr) (a : ZMod (D.N1 + D.S.card + 100 + 1) → A × A) (W : Q ⊕ R → Fin 5 → A) (hu : ∀ i, IsUnit (W i 2))
    (ra : ∀ t, L.π (a t).1 = col D.N1 (XS D.S fr) t.val)
    (ha : ∀ t, ∀ k : ℕ, col D.N1 (XS D.S fr) t.val = k → a t = ptA (k : A))
    (hc : ∀ (i : Q ⊕ R) t r, okc D.N1 D.M1 D.S.card (XS D.S fr) (D.C fr) t r → (D.C fr i).F (col D.N1 (XS D.S fr) t.val) (r.val : ℝ) = 0 → cv (a t) (r.val : A) (W i) = 0) :
    ∃ P : ℤ → A × A, PA L D fr P ∧ ∀ t : ZMod (D.N1 + D.S.card + 100 + 1), a t = P (xi (col D.N1 (XS D.S fr) t.val)) := by
  have hX : (XS D.S fr).card = D.S.card := card_XS V.f _
  have hlt := O.slt
  have co := Dat.code O V
  have S0 := Dat.sys O V
  have nneq : nn D.N1 (XS D.S fr) = D.N1 + D.S.card + 100 + 1 := by simp only [nn, hX]
  have cc := fun (t : ZMod (D.N1 + D.S.card + 100 + 1)) => col_code V.f hlt (t := t.val) (by rw [nneq]; exact ZMod.val_lt t)
  have tau : ∀ y, Cd D.N1 D.S y → ∃ t : ZMod (D.N1 + D.S.card + 100 + 1), xi (col D.N1 (XS D.S fr) t.val) = y ∧ col D.N1 (XS D.S fr) t.val = vl fr y := by
    intro y hy
    obtain ⟨t, h1, h2, h3⟩ := code_surj V.f hlt hy
    rw [nneq] at h1
    have v : ((t : ℕ) : ZMod (D.N1 + D.S.card + 100 + 1)).val = t := ZMod.val_cast_of_lt h1
    exact ⟨(t : ZMod _), by rw [v]; exact ⟨h3, h2⟩⟩
  choose! τ hτ using tau
  have mono : ∀ t t' : ZMod (D.N1 + D.S.card + 100 + 1), t.val < t'.val → xi (col D.N1 (XS D.S fr) t.val) < xi (col D.N1 (XS D.S fr) t'.val) :=
    fun t t' q => code_lt V.f hlt q (by rw [nneq]; exact ZMod.val_lt t')
  have inj : ∀ (t : ZMod (D.N1 + D.S.card + 100 + 1)) (y : ℤ), Cd D.N1 D.S y → xi (col D.N1 (XS D.S fr) t.val) = y → t = τ y := by
    intro t y hy e
    apply ZMod.val_injective
    rcases Nat.lt_trichotomy t.val (τ y).val with q | q | q
    · have := mono _ _ q; rw [e, (hτ y hy).1] at this; exact absurd this (lt_irrefl _)
    · exact q
    · have := mono _ _ q; rw [e, (hτ y hy).1] at this; exact absurd this (lt_irrefl _)
  have ev : ∀ m : ℕ, m ≤ D.N1 + 100 → a (τ (2 * m)) = ptA (m : A) := by
    intro m hm
    refine ha _ m ?_
    rw [(hτ (2 * m) (Or.inl ⟨m, hm, rfl⟩)).2, vl_even]; simp
  have rval : ∀ z : ℕ, z < mm D.M1 → ((z : ℕ) : ZMod (mm D.M1)).val = z := fun z hz => ZMod.val_cast_of_lt hz
  have V0 : ∀ (i : Q ⊕ R), ∀ y, Cd D.N1 D.S y → ∀ z : ℕ, z < mm D.M1 → D.Rm i y z → cv (a (τ y)) (z : A) (W i) = 0 := by
    intro i y hy z hz hR
    have F0 : (D.C fr i).F (col D.N1 (XS D.S fr) (τ y).val) (((z : ℕ) : ZMod (mm D.M1)).val : ℝ) = 0 := by
      rw [rval z hz, (hτ y hy).2]; exact (co.zero i y hy z).2 hR
    have q := hc i (τ y) (z : ZMod (mm D.M1)) (rim_okc S0 hX i _ _ F0) F0
    rwa [rval z hz] at q
  refine ⟨fun y => a (τ y), ⟨ev, fun y hy => by rw [ra, (hτ y hy).2], ?_, ?_⟩, fun t => ?_⟩
  · -- chord caps
    intro q
    have l := O.low (.inl q)
    obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = D.T (.inl q) := ⟨(D.T (.inl q)).toNat, by unfold Dat.T; omega⟩
    have hT' : T + 1 < mm D.M1 := by unfold Dat.T at hT; simp only [mm, Dat.M1]; omega
    have o := O.ord q
    have R0 : ∀ y : ℤ, (D.Rm (.inl q) y (T : ℕ) ↔ y = D.o1 q ∨ y = D.o2 q) := by
      intro y; show CR _ _ _ _ _ _ _ ↔ _; unfold CR; omega
    have R1 : ∀ y : ℤ, (D.Rm (.inl q) y (T + 1 : ℕ) ↔ y = D.o3 q ∨ y = D.o4 q) := by
      intro y; show CR _ _ _ _ _ _ _ ↔ _; unfold CR; push_cast; omega
    obtain ⟨c1, c2, c3, c4⟩ := O.cd q
    exact crossA (hu (.inl q)) (V0 _ _ c1.cd T (by omega) ((R0 _).2 (Or.inl rfl))) (V0 _ _ c2.cd T (by omega) ((R0 _).2 (Or.inr rfl)))
      (V0 _ _ c3.cd (T + 1) hT' ((R1 _).2 (Or.inl rfl))) (V0 _ _ c4.cd (T + 1) hT' ((R1 _).2 (Or.inr rfl)))
  · -- square caps
    intro r u m w hu' hm hw hq
    have l := O.low (.inr r)
    have e3 := O.e3 r
    obtain ⟨c0, c1, c2, c3⟩ := Dat.cbe O r
    obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = D.T (.inr r) := ⟨(D.T (.inr r)).toNat, by unfold Dat.T; omega⟩
    have hT' : 5 ≤ T ∧ T + 7 < mm D.M1 := by unfold Dat.T at hT; simp only [mm, Dat.M1]; omega
    have h5 : ((T - 5 : ℕ) : A) = (T : A) - 5 := by rw [Nat.cast_sub hT'.1]; norm_num
    have hE : a (τ (2 * D.e r)) = ptA (D.e r : A) := by
      obtain ⟨n, hn⟩ : ∃ n : ℕ, D.e r = n := ⟨(D.e r).toNat, by omega⟩
      rw [hn, ev n (by omega)]; simp
    have Rs : ∀ y z : ℤ, D.Rm (.inr r) y z ↔ QR (y - 2 * D.e r) (z - D.T (.inr r)) := fun y z => Iff.rfl
    have r1 := V0 _ _ c0.cd (T + 5) (by omega) ((Rs _ _).2 (by unfold QR; omega))
    have r2 := V0 _ _ c0.cd (T - 5) (by omega) ((Rs _ _).2 (by unfold QR; omega))
    have r3 := V0 _ _ c3.cd (T + 5) (by omega) ((Rs _ _).2 (by unfold QR; omega))
    have r4 := V0 _ _ c1.cd (T + 7) (by omega) ((Rs _ _).2 (by unfold QR; omega))
    have r5 := V0 _ _ c2.cd (T + 1) (by omega) ((Rs _ _).2 (by unfold QR; omega))
    rw [hE] at r1 r2
    rw [hw] at r3; rw [hu'] at r4; rw [hm] at r5
    rw [h5] at r2
    push_cast at r1 r3 r4 r5
    exact sq_algA L (hu (.inr r)) hq r1 r2 r3 r4 r5
  · show a t = a (τ _)
    rw [← inj t _ (cc t).2 rfl]

end

section

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] [DecidableEq I] [DecidableEq K] {E : ES I K R} {x0 : I → ℝ} {L : Loc A}
/-- the sums alone -/
def noSq (E : ES I K R) : ES I K Empty := ⟨E.a, E.b, E.c, E.g, Empty.elim, Empty.elim, Empty.elim⟩

/-- u + m = 2/3 OVER A -/
theorem um_A (h : E.Ok) (h0 : E.Sl x0) {z : I → A} (res : ∀ i, L.π (z i) = x0 i) (ln : ∀ k, z (E.a k) + z (E.b k) = z (E.c k) + (E.g k : A)) (r : R) :
    3 * (z (E.m r) + z (E.u r)) = 2 := by
  have k := van_pt (L := L) (E := noSq E) (v0 := x0) ⟨h0.bd, h0.ln, fun r => r.elim⟩ (z := z) ⟨res, ln, fun r => r.elim⟩ (3 * (X (E.m r) + X (E.u r)) - 2) fun y hy => by
    have := h.um y hy.1 hy.2 r
    simp only [map_sub, map_mul, map_add, map_ofNat, eval_X]
    rw [this]; ring
  simp only [map_sub, map_mul, map_add, map_ofNat, aeval_X] at k
  linear_combination k

/-- THE A-POINT OF PLANAR DATA -/
theorem solveA (N : ℕ) (h : E.Ok) (h0 : E.Sl x0) {P : ℤ → A × A} (H : PA L (lay E N) (fv E x0) P) :
    ∃ z : I → A, APt L E x0 z ∧ ∀ j : Jc I K R, P (2 * (pl j : ℤ) + 1) = ptA ((pl j : A) + z (E.nm j)) := by
  have O := lay_ok E N h
  have en : (lay E N).N1 = N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 100 := rfl
  have h15 : ∀ i : I, 15 ≤ hp i := fun i => by unfold hp; omega
  have Hm : ∀ i : I, ∃ x : A, P (2 * (hp i : ℤ) + 1) = ptA ((hp i : A) + x) ∧ P (2 * ((hp i : ℤ) + 4) + 1) = ptA ((hp i : A) + 4 + x) := by
    intro i
    have b1 := hp_lt' i; have b2 := h15 i
    have a1 := H.crs (.inl (i, .x)); have a2 := H.crs (.inl (i, .y)); have a3 := H.crs (.inl (i, .z))
    simp only [lay, o1, o2, o3, o4] at a1 a2 a3
    rw [H.evz _ (by omega) (by omega), H.evz _ (by omega) (by omega)] at a1 a2 a3
    simp only [ptA] at a1 a2 a3
    push_cast at a1 a2 a3
    obtain ⟨r1, r2, r3⟩ := homeA L (P := (hp i : A)) (u := (P (2 * (hp i : ℤ) + 1)).1) (v := (P (2 * (hp i : ℤ) + 1)).2) (u' := (P (2 * ((hp i : ℤ) + 4) + 1)).1) (v' := (P (2 * ((hp i : ℤ) + 4) + 1)).2)
      (by linear_combination a1) (by linear_combination a2) (by linear_combination a3)
    refine ⟨(P (2 * (hp i : ℤ) + 1)).1 - hp i, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · simp only [ptA]; ring
    · simp only [ptA]; rw [r3]; ring
    · simp only [ptA]; rw [r1]; ring
    · simp only [ptA]; rw [r2]; ring
  choose z h1 h4 using Hm
  have res : ∀ i, L.π (z i) = x0 i := fun i => by
    have k := H.res _ (cbO E N (.inl (i, false))).cd
    have e : (2 * (pl (.inl (i, false) : Jc I K R) : ℤ) + 1) = 2 * (hp i : ℤ) + 1 := rfl
    rw [e, h1 i, vl_odd, fv_h] at k
    simp only [ptA, map_add, map_natCast, Int.cast_natCast] at k
    linarith
  have cp : ∀ t s, P (2 * (sl I t s : ℤ) + 1) = ptA ((sl I t s : A) + z (E.nt t s)) := by
    intro t s
    have b1 := hp_lt (E.nt t s) t s; have b2 := h15 (E.nt t s); have b3 := sl_lt (I := I) t s
    have k := h0.bd (E.nt t s)
    have c1 := cm_bd E t s false; have c2 := cm_bd E t s true
    have a1 := H.crs (.inr (.inl (t, s, false))); have a2 := H.crs (.inr (.inl (t, s, true)))
    have cc : cm E t s true = cm E t s false + 1 := by unfold cm; simp
    simp only [lay, o1, o2, o3, o4] at a1 a2
    rw [H.evz _ (by omega) (by omega), H.evz _ (by omega) (by omega), h1] at a1 a2
    rw [cc] at a2
    simp only [ptA] at a1 a2
    push_cast at a1 a2
    have m2 : (hp (E.nt t s) : ℝ) + 2 ≤ cm E t s false := by exact_mod_cast c1.1
    have D0 : (hp (E.nt t s) : ℝ) + 24 ≤ sl I t s := by exact_mod_cast b1
    obtain ⟨r1, r2⟩ := copyA (u := (hp (E.nt t s) : A) + z (E.nt t s)) (U := (P (2 * (sl I t s : ℤ) + 1)).1) (V := (P (2 * (sl I t s : ℤ) + 1)).2) (i := (cm E t s false : A)) (D := (sl I t s : A) - hp (E.nt t s))
      (by linear_combination a1) (by linear_combination a2)
      (L.unit (by simp only [map_sub, map_add, map_natCast, map_intCast, res]; intro q; linarith))
      (L.unit (by simp only [map_sub, map_add, map_natCast, map_intCast, map_one, res]; intro q; linarith))
    exact Prod.ext (by rw [r1]; simp only [ptA]; ring) (by rw [r2]; simp only [ptA]; ring)
  have ln : ∀ k, z (E.a k) + z (E.b k) = z (E.c k) + (E.g k : A) := by
    intro k
    have a := H.crs (.inr (.inr k))
    have g := h.g01 k
    have b3 := sl_lt (I := I) (Sum.inl k : K ⊕ R) .x
    simp only [lay, o1, o2, o3, o4] at a
    rw [cp, cp, cp, H.evz _ (by omega) (by simp only [sl, PT4.Gf.off] at b3; omega)] at a
    simp only [ptA, sl, PT4.Gf.off, ES.nt] at a
    push_cast at a
    have a1 := h0.bd (E.a k); have a2 := h0.bd (E.b k); have a3 := h0.bd (E.c k)
    have g0 : (0 : ℝ) ≤ E.g k := by rcases g with q | q <;> rw [q] <;> norm_num
    have v1 : IsUnit (28 + (E.g k : A) - z (E.c k)) := L.unit (by simp only [map_sub, map_add, map_intCast, map_ofNat, res]; intro q; linarith)
    have v2 : IsUnit (4 + z (E.b k) - z (E.a k)) := L.unit (by simp only [map_sub, map_add, map_ofNat, res]; intro q; linarith)
    have key : ((28 + (E.g k : A) - z (E.c k)) * (4 + z (E.b k) - z (E.a k))) * (z (E.a k) + z (E.b k) - z (E.c k) - E.g k) = 0 := by linear_combination a
    have := (v1.mul v2).mul_right_eq_zero.1 key
    linear_combination this
  refine ⟨z, ⟨res, ln, fun r => ?_⟩, ?_⟩
  · have x1 := cp (.inr r) .x; have x2 := cp (.inr r) .y; have x3 := cp (.inr r) .z
    have k := h0.bd (E.w r)
    have q := H.sq r (z (E.u r)) (z (E.m r)) (z (E.w r))
      (by have e : 2 * (lay E N).e r + 5 = 2 * (sl I (Sum.inr r : K ⊕ R) .y : ℤ) + 1 := by simp only [lay, sl, PT4.Gf.off]; push_cast; ring
          rw [e, x2]; simp only [lay, sl, PT4.Gf.off, ES.nt]; congr 1; push_cast; ring)
      (by have e : 2 * (lay E N).e r + -3 = 2 * (sl I (Sum.inr r : K ⊕ R) .x : ℤ) + 1 := by simp only [lay, sl, PT4.Gf.off]; push_cast; ring
          rw [e, x1]; simp only [lay, sl, PT4.Gf.off, ES.nt]; congr 1; push_cast; ring)
      (by have e : 2 * (lay E N).e r + 29 = 2 * (sl I (Sum.inr r : K ⊕ R) .z : ℤ) + 1 := by simp only [lay, sl, PT4.Gf.off]; push_cast; ring
          rw [e, x3]; simp only [lay, sl, PT4.Gf.off, ES.nt]; congr 1; push_cast; ring)
      (L.unit (by simp only [map_add, map_ofNat, res]; intro q; linarith))
    have um := um_A h h0 res ln r
    linear_combination -3 * q - (14 + z (E.w r)) * um
  · rintro (⟨i, b⟩ | ⟨t, s⟩)
    · cases b
      · exact h1 i
      · have := h4 i
        simp only [pl, ES.nm]; push_cast; exact this
    · exact cp t s

end

end

end PT4.LocSb
