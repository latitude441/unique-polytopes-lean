/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Engine

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE ENGINE OVER A, BOTH DIRECTIONS. (1) `engineA`: lifts over A of the columns and caps of a grid of the engine whose rim values vanish over A give an A-realization of the polytope Qc. (2) `colA`: two such lifts with the first
five columns 0, 1, 2, 3, 4 whose A-realizations are equivalent (GL over A, factors with positive residue) have the same columns.
HAND PROOF. (1) `areal_lift` of `Library/LocalStructure/Engine.lean` with the real chart of `chart_c` of `Library/LocalStructure/Helpers.lean`, the span of the vectors (`span_grid` of `Library/LocalStructure/Helpers.lean`) and the lifts `liftA` of `Library/LocalStructure/Engine.lean`.
(2) Let g(X v) = u v X' v. Then Φ = Q g P satisfies Φ(G v) = u v G' v. The rows 0..3 and the columns 0..3 are the same vectors uu r, vv t for both lifts, so they are eigenvectors of Φ. From uu3 - 3uu2 + 3uu1 - uu0 = 0 the four
factors are equal (the coordinates 0, 3, 4 give 6(l3 - l2) = 0 and so on; 6 is a unit in A); the same for vv. uu2 - 2uu1 + uu0 = vv2 - 2vv1 + vv0 = (2,0,0,0,0) makes the two factors equal; then 2(p,-q,1,0,0) is a combination of vv0, vv1
and (2,0,0,0,0), so Φ is a multiple ν of the identity on all vectors (p, -q, 1, 0, 0). A column side is such a vector: ν S_t = u_t S'_t; the third coordinate gives ν = u_t, a unit, so the sums of neighbour columns agree, and the columns agree
by induction from column 0.
FIDELITY. `XA` is the A-realization made from the lifts, with one fixed real chart (a choice from chart_c). `colA` is for every A, every pair of lifts, every t below the number of columns.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
Lifts over A of the columns and caps of a grid of `Library/LocalStructure/Helpers.lean`, with rim values that are 0 over A, give an A-realization of its polytope (`engineA`). If two such lifts have the first five columns 0, 1, 2, 3, 4 and give equivalent A-realizations, then all their columns are equal (`colA`).
-/

/-! # Local structure: columns

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module Matrix PT4.Red PT4.Arith PT4.Cls PT4.Nil
namespace PT4.LocSch

section

variable {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A}
variable {ι : Type} [Finite ι] {N1 M1 c : ℕ} {X : Finset ℝ} {C : ι → Ell}
/-- the real chart of the engine (one choice) -/
noncomputable def thC (hA : Sys0 N1 M1 X C) (h : X.card = c) : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ) := Classical.choose (chart_c (ι := ι) hA h)

/-- THE A-REALIZATION OF LIFTS fA (columns) AND EA (caps); the rows are the integers -/
noncomputable def XA (hA : Sys0 N1 M1 X C) (h : X.card = c) (fA : ℕ → A) (EA : (ι ⊕ {d : Ix0 // d.Ok N1 M1 c}) → Fin 5 → A) (v : VV ι N1 M1 c) : Fin 5 → A :=
  (Pm (thC hA h)).map (algebraMap ℝ A) *ᵥ gvecA (N1 + c + 100 + 1) (mm M1) fA (fun k => (k : A)) EA v

/-- THE ENGINE OVER A -/
theorem engineA (hA : Sys0 N1 M1 X C) (h : X.card = c) (G : Grid (N1 + c + 100 + 1) (mm M1) (col N1 X) (fun k => (k : ℝ)) (EE N1 M1 c X C))
    {fA : ℕ → A} {EA : (ι ⊕ {d : Ix0 // d.Ok N1 M1 c}) → Fin 5 → A} (hf : ∀ t, L.π (fA t) = col N1 X t) (hE : ∀ κ, L.pv (EA κ) = (EE N1 M1 c X C κ).vec)
    (R : RimA (N1 + c + 100 + 1) (mm M1) fA (fun k => (k : A)) EA (col N1 X) (fun k => (k : ℝ)) (EE N1 M1 c X C)) :
    AReal L (Qc N1 M1 c X C h) (XA hA h fA EA) := by
  obtain ⟨ρ, k⟩ := Classical.choose_spec (chart_c (ι := ι) hA h)
  have hg : ∀ t : ℕ, L.π ((t : ℕ) : A) = (t : ℝ) := fun t => map_natCast _ t
  exact areal_lift k _ (pv_gvecA hf hg hE) (span_grid G) (liftA G R hf hg hE)

/-- the row vectors and column vectors with integer entries, over A -/
def uuA (r : A) : Fin 5 → A := ![r * (r + 1), 0, 0, -(r + (r + 1)), 1]

def vvA (t : A) : Fin 5 → A := ![t * (t + 1), -(t + (t + 1)), 1, 0, 0]

theorem two_unit (L : Loc A) : IsUnit (2 : A) := L.unit (by rw [map_ofNat]; norm_num)

theorem six_unit (L : Loc A) : IsUnit (6 : A) := L.unit (by rw [map_ofNat]; norm_num)

/-- four equal factors from the relation x3 - 3 x2 + 3 x1 - x0 = 0 in coordinates i0, i3, i4 -/
theorem four_eq (L : Loc A) {l0 l1 l2 l3 : A} (c0 : 12 * l3 - 18 * l2 + 6 * l1 = 0) (c3 : -7 * l3 + 15 * l2 - 9 * l1 + l0 = 0) (c4 : l3 - 3 * l2 + 3 * l1 - l0 = 0) :
    l1 = l0 ∧ l2 = l0 ∧ l3 = l0 := by
  have a : 6 * (l3 - l2) = 0 := by linear_combination c0 + c3 + c4
  have a' : l3 - l2 = 0 := (six_unit L).mul_right_eq_zero.1 a
  have b : 6 * (l3 - l1) = 0 := by linear_combination 18 * a' - c0
  have b' : l3 - l1 = 0 := (six_unit L).mul_right_eq_zero.1 b
  have c' : l3 - l0 = 0 := by linear_combination c4 - 3 * a' + 3 * b'
  refine ⟨by linear_combination c' - b', by linear_combination c' - a', by linear_combination c'⟩

/-- A LINEAR MAP WITH THE FIRST ROW AND COLUMN VECTORS AS EIGENVECTORS IS A MULTIPLE OF THE IDENTITY ON THE VECTORS (p, -q, 1, 0, 0) -/
theorem eigA (L : Loc A) (Φ : (Fin 5 → A) →ₗ[A] (Fin 5 → A)) (l k : Fin 4 → A) (U0 : Φ (uuA 0) = l 0 • uuA 0) (U1 : Φ (uuA 1) = l 1 • uuA 1) (U2 : Φ (uuA 2) = l 2 • uuA 2) (U3 : Φ (uuA 3) = l 3 • uuA 3)
    (W0 : Φ (vvA 0) = k 0 • vvA 0) (W1 : Φ (vvA 1) = k 1 • vvA 1) (W2 : Φ (vvA 2) = k 2 • vvA 2) (W3 : Φ (vvA 3) = k 3 • vvA 3) :
    ∃ ν : A, ∀ p q : A, Φ ![p, -q, 1, 0, 0] = ν • ![p, -q, 1, 0, 0] := by
  have rel : ∀ x0 x1 x2 x3 : Fin 5 → A, Φ x3 - 3 • Φ x2 + 3 • Φ x1 - Φ x0 = Φ (x3 - 3 • x2 + 3 • x1 - x0) := fun _ _ _ _ => by rw [map_sub, map_add, map_sub, map_nsmul, map_nsmul]
  have zu : uuA (3 : A) - 3 • uuA (2 : A) + 3 • uuA (1 : A) - uuA (0 : A) = 0 := by ext i; fin_cases i <;> simp [uuA] <;> ring
  have zv : vvA (3 : A) - 3 • vvA (2 : A) + 3 • vvA (1 : A) - vvA (0 : A) = 0 := by ext i; fin_cases i <;> simp [vvA] <;> ring
  have eu := rel (uuA 0) (uuA 1) (uuA 2) (uuA 3)
  rw [zu, map_zero, U0, U1, U2, U3] at eu
  have ev := rel (vvA 0) (vvA 1) (vvA 2) (vvA 3)
  rw [zv, map_zero, W0, W1, W2, W3] at ev
  have u0 := congrFun eu 0; have u3 := congrFun eu 3; have u4 := congrFun eu 4
  have v0 := congrFun ev 0; have v1 := congrFun ev 1; have v2 := congrFun ev 2
  simp [uuA] at u0 u3 u4
  simp [vvA] at v0 v1 v2
  obtain ⟨e1, e2, e3⟩ := four_eq L (l0 := l 0) (l1 := l 1) (l2 := l 2) (l3 := l 3) (by linear_combination u0) (by linear_combination u3) (by linear_combination u4)
  obtain ⟨f1, f2, f3⟩ := four_eq L (l0 := k 0) (l1 := k 1) (l2 := k 2) (l3 := k 3) (by linear_combination v0) (by linear_combination v1) (by linear_combination v2)
  have w1 : Φ ![2, 0, 0, 0, 0] = l 0 • ![2, 0, 0, 0, 0] := by
    have : (![2, 0, 0, 0, 0] : Fin 5 → A) = uuA 2 - 2 • uuA 1 + uuA 0 := by ext i; fin_cases i <;> simp [uuA] <;> ring
    rw [this, map_add, map_sub, map_nsmul, U0, U1, U2, e1, e2]; module
  have w2 : Φ ![2, 0, 0, 0, 0] = k 0 • ![2, 0, 0, 0, 0] := by
    have : (![2, 0, 0, 0, 0] : Fin 5 → A) = vvA 2 - 2 • vvA 1 + vvA 0 := by ext i; fin_cases i <;> simp [vvA] <;> ring
    rw [this, map_add, map_sub, map_nsmul, W0, W1, W2, f1, f2]; module
  have e : k 0 = l 0 := by
    have k' := congrFun (w2.symm.trans w1) 0
    simp at k'
    have : 2 * (k 0 - l 0) = 0 := by linear_combination k'
    exact sub_eq_zero.1 ((two_unit L).mul_right_eq_zero.1 this)
  refine ⟨k 0, fun p q => ?_⟩
  have h2 : (2 : A) • (![p, -q, 1, 0, 0] : Fin 5 → A) = (2 - (q - 1)) • vvA 0 + (q - 1) • vvA 1 + (p - (q - 1)) • ![2, 0, 0, 0, 0] := by
    ext i; fin_cases i <;> simp [vvA] <;> ring
  have h3 : (2 : A) • Φ ![p, -q, 1, 0, 0] = (2 : A) • (k 0 • ![p, -q, 1, 0, 0]) := by
    rw [← map_smul, h2, map_add, map_add, map_smul, map_smul, map_smul, W0, W1, f1, w1, ← e, smul_comm (2 : A) (k 0), h2]; module
  exact (two_unit L).smul_left_cancel.1 h3

theorem rowv {n m : ℕ} {κ : Type} (f : ℕ → A) (E : κ → Fin 5 → A) {r : ℕ} (hr : r + 1 < m) :
    gvecA n m f (fun k => (k : A)) E (.inr (.inl ((r : ℕ) : ZMod m))) = uuA (r : A) := by
  simp only [gvecA, sideA, ZMod.val_cast_of_lt (by omega : r < m), hr, ite_true]
  ext i; fin_cases i <;> simp [uuA]

theorem sidev {n m : ℕ} {κ : Type} (f : ℕ → A) (E : κ → Fin 5 → A) {t : ℕ} (ht : t + 1 < n) :
    gvecA n m f (fun k => (k : A)) E (.inl ((t : ℕ) : ZMod n)) = ![f t * f (t + 1), -(f t + f (t + 1)), 1, 0, 0] := by
  simp only [gvecA, sideA, ZMod.val_cast_of_lt (by omega : t < n), ht, ite_true]
  ext i; fin_cases i <;> simp

/-- EQUIVALENT A-REALIZATIONS OF THE ENGINE HAVE THE SAME COLUMNS -/
theorem colA (hA : Sys0 N1 M1 X C) (h : X.card = c) {fA fA' : ℕ → A} {EA EA' : (ι ⊕ {d : Ix0 // d.Ok N1 M1 c}) → Fin 5 → A}
    (h4 : ∀ t : ℕ, t ≤ 4 → fA t = t) (h4' : ∀ t : ℕ, t ≤ 4 → fA' t = t) (e : Eqv L (XA hA h fA EA) (XA hA h fA' EA')) :
    ∀ t, t < N1 + c + 100 + 1 → fA t = fA' t := by
  obtain ⟨g, u, hu⟩ := e
  set P := (Pm (thC hA h)).map (algebraMap ℝ A) with hP
  set Q := (Qm (thC hA h)).map (algebraMap ℝ A) with hQ
  have QPA : Q * P = 1 := by rw [hP, hQ, ← Matrix.map_mul, QP, Matrix.map_one _ (map_zero _) (map_one _)]
  let Φ : (Fin 5 → A) →ₗ[A] (Fin 5 → A) := Matrix.mulVecLin Q ∘ₗ g.toLinearMap ∘ₗ Matrix.mulVecLin P
  have key : ∀ v, Φ (gvecA (N1 + c + 100 + 1) (mm M1) fA (fun k => (k : A)) EA v) = u v • gvecA (N1 + c + 100 + 1) (mm M1) fA' (fun k => (k : A)) EA' v := by
    intro v
    have e2 : g (P *ᵥ gvecA (N1 + c + 100 + 1) (mm M1) fA (fun k => (k : A)) EA v) = u v • (P *ᵥ gvecA (N1 + c + 100 + 1) (mm M1) fA' (fun k => (k : A)) EA' v) := (hu v).2
    show Q *ᵥ g (P *ᵥ _) = _
    rw [e2, Matrix.mulVec_smul, Matrix.mulVec_mulVec, QPA, Matrix.one_mulVec]
  have hm : ∀ r : ℕ, r ≤ 3 → r + 1 < mm M1 := fun r hr => by simp only [mm]; omega
  have U : ∀ r : ℕ, r ≤ 3 → Φ (uuA (r : A)) = u (.inr (.inl ((r : ℕ) : ZMod (mm M1)))) • uuA (r : A) := fun r hr => by
    have := key (.inr (.inl ((r : ℕ) : ZMod (mm M1))))
    rwa [rowv _ _ (hm r hr), rowv _ _ (hm r hr)] at this
  have hc : ∀ t : ℕ, t ≤ 3 → gvecA (N1 + c + 100 + 1) (mm M1) fA (fun k => (k : A)) EA (.inl ((t : ℕ) : ZMod (N1 + c + 100 + 1))) = vvA (t : A) ∧
      gvecA (N1 + c + 100 + 1) (mm M1) fA' (fun k => (k : A)) EA' (.inl ((t : ℕ) : ZMod (N1 + c + 100 + 1))) = vvA (t : A) := fun t ht => by
    rw [sidev _ _ (by omega), sidev _ _ (by omega), h4 t (by omega), h4 (t + 1) (by omega), h4' t (by omega), h4' (t + 1) (by omega)]
    refine ⟨?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [vvA])
  have W : ∀ t : ℕ, t ≤ 3 → Φ (vvA (t : A)) = u (.inl ((t : ℕ) : ZMod (N1 + c + 100 + 1))) • vvA (t : A) := fun t ht => by
    have := key (.inl ((t : ℕ) : ZMod (N1 + c + 100 + 1)))
    rwa [(hc t ht).1, (hc t ht).2] at this
  have U0 := U 0 (by norm_num); have U1 := U 1 (by norm_num); have U2 := U 2 (by norm_num); have U3 := U 3 (by norm_num)
  have W0 := W 0 (by norm_num); have W1 := W 1 (by norm_num); have W2 := W 2 (by norm_num); have W3 := W 3 (by norm_num)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at U0 U1 U2 U3 W0 W1 W2 W3
  obtain ⟨ν, all⟩ := eigA L Φ ![_, _, _, _] ![_, _, _, _] U0 U1 U2 U3 W0 W1 W2 W3
  intro t
  induction t with
  | zero => intro _; rw [h4 0 (by omega), h4' 0 (by omega)]
  | succ t ih =>
    intro ht
    have i := ih (by omega)
    have k := key (.inl ((t : ℕ) : ZMod (N1 + c + 100 + 1)))
    rw [sidev _ _ ht, sidev _ _ ht, all] at k
    have k1 := congrFun k 1; have k2 := congrFun k 2
    simp at k1 k2
    have uu : IsUnit (u (.inl ((t : ℕ) : ZMod (N1 + c + 100 + 1)))) := L.unit (hu _).1.ne'
    rw [k2] at k1
    have z : u (.inl ((t : ℕ) : ZMod (N1 + c + 100 + 1))) * ((fA t + fA (t + 1)) - (fA' t + fA' (t + 1))) = 0 := by linear_combination -k1
    have z' := sub_eq_zero.1 (uu.mul_right_eq_zero.1 z)
    rw [i] at z'
    linear_combination z'

end

end PT4.LocSch
