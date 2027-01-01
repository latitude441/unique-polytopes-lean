/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Matrices
public import Library.LocalStructure.AlgebraicPoints
public import Library.LocalStructure.Powers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The variables are the entries of a matrix, vertices by facets. The equations g: the entry is 0 at an incidence; the entry is 1 on a spanning forest T of the graph of the non-incidences; all minors of size d + 2 are 0. The inequalities h: the entries at the non-incidences are positive. All these polynomials have rational coefficients.
The real points of {g = 0, h > 0} are the slack matrices in normal form (rank at most d + 1 is the same as: all minors of size d + 2 are 0; `Library/LocalStructure/Helpers.lean`), and these are the classes of the realizations with the names and the faces of v. For the A-realizations of one realization w use the bijection of `Library/LocalStructure/Matrices.lean` (`fm_real`, `fm_inj`, `fm_surj`) with the residue c, the matrix of w; the map uses a fixed real matrix, so it commutes with all homomorphisms over ℝ.
`only_if`: take w = v. If v is projectively unique, let x be a real zero of g with |x_p - c_p| < ε for all p, where ε is the least entry c_p at the non-incidences. Then x_p > 0 there, so x is a point of {g = 0, h > 0}. This set has one point, so x = c.

=== STATEMENTS
`sys'`: the classes of the realizations of a d-polytope v, and the classes of A-realizations at each of them, are given by one system of polynomials over ℚ. `only_if`: for every d-polytope v there are polynomials g_1, .., g_r over ℚ in n variables and a real point c with g(c) = 0 such that, for each test ring A, the classes of A-realizations of v are in bijection with the x in A^n with the residue c and g(x) = 0, compatible with all homomorphisms of test rings; if v is projectively unique, then c is an isolated real zero of g.
FIDELITY. A test ring is `Loc` of `Library/LocalStructure/TestRings.lean`. `BS g h` is {s : g(s) = 0, h(s) > 0}. `Dfd v g c` says that there are such bijections, given by one A-realization for each point. `IsoZ g c` says that c is an isolated real zero of g. The systems can have redundant equations and variables; there is no statement on their size.
-/

/-! # Local structure: equations

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module Matrix MvPolynomial
set_option linter.unusedSectionVars false
namespace PT4.LocShp

def BS {n r t : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (h : Fin t → MvPolynomial (Fin n) ℚ) : Type := {s : Fin n → ℝ // (∀ j, pev (g j) s = 0) ∧ ∀ k, 0 < pev (h k) s}

end PT4.LocShp

namespace PT4.LocSco

open PT4.LocSch PT4.GConv PT4.LocShp
open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)
open PT4.G (Real Cls cl Over base cl_eq cl_surj)
open PT4Fin (Eh hom)

/-- the words of `Df`, in dimension d -/
def Dfd {V : Type} {d : ℕ} (v : V → Fin d → ℝ) {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) : Prop :=
  ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zr g c L → V → Fin (d + 1) → A,
    (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), (∀ x, AReal L v (F A L x)) ∧ (∀ x x', Eqv L (F A L x) (F A L x') → x = x') ∧ ∀ X, AReal L v X → ∃ x, Eqv L (F A L x) X) ∧
    ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B), (∀ a, LB.π (φ a) = LA.π a) → ∀ (x : Zr g c LA) (z : Zr g c LB), (∀ i, z.1 i = φ (x.1 i)) →
      Eqv LB (fun i k => φ (F A LA x i k)) (F B LB z)

/-- c is an isolated real common zero of g -/
def IsoZ {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) : Prop :=
  (∀ j, pev (g j) c = 0) ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin n → ℝ, (∀ j, pev (g j) x = 0) → (∀ i, |x i - c i| < ε) → x = c

instance {n r t : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (h : Fin t → MvPolynomial (Fin n) ℚ) : TopologicalSpace (BS g h) :=
  inferInstanceAs (TopologicalSpace {s : Fin n → ℝ // (∀ j, pev (g j) s = 0) ∧ ∀ k, 0 < pev (h k) s})

section

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℝ A]
theorem pv_X (i : Fin n) (x : Fin n → A) : pev (X i) x = x i := by simp [pev]

theorem pv_X1 (i : Fin n) (x : Fin n → A) : pev (X i - 1) x = x i - 1 := by simp [pev]

theorem pv_0 (x : Fin n → A) : pev 0 x = 0 := by simp [pev]

theorem pv_det {m : ℕ} (f : Fin m → Fin m → Fin n) (x : Fin n → A) : pev (Matrix.of fun s l => (X (f s l) : MvPolynomial (Fin n) ℚ)).det x = (Matrix.of fun s l => x (f s l)).det := by
  unfold pev
  rw [RingHom.map_det, AlgHom.map_det]
  congr 1
  ext s l; simp

end

section sys

variable {V : Type} [Fintype V] {d : ℕ} (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Fac v))
/-- the names of the variables -/
noncomputable def en : V × Fac v ≃ Fin (Fintype.card (V × Fac v)) := Fintype.equivFin _

/-- the names of the equations -/
abbrev EqI : Type := (V × Fac v) ⊕ ((V × Fac v) ⊕ ((Fin (d + 1 + 1) → V) × (Fin (d + 1 + 1) → Fac v)))

noncomputable instance : Fintype (EqI v) := by classical exact inferInstance

open Classical in

/-- the equations -/
noncomputable def eqn : EqI v → MvPolynomial (Fin (Fintype.card (V × Fac v))) ℚ
  | .inl p => if p.1 ∈ p.2.1 then X (en v p) else 0
  | .inr (.inl p) => if T.Adj (.inl p.1) (.inr p.2) then X (en v p) - 1 else 0
  | .inr (.inr q) => (Matrix.of fun s l => X (en v (q.1 s, q.2 l))).det

noncomputable def gs : Fin (Fintype.card (EqI v)) → MvPolynomial (Fin (Fintype.card (V × Fac v))) ℚ := fun j => eqn v T ((Fintype.equivFin (EqI v)).symm j)

/-- the non-incidences -/
abbrev NonI : Type := {p : V × Fac v // p.1 ∉ p.2.1}

noncomputable instance : Fintype (NonI v) := Fintype.ofFinite _

noncomputable def hs : Fin (Fintype.card (NonI v)) → MvPolynomial (Fin (Fintype.card (V × Fac v))) ℚ := fun k => X (en v ((Fintype.equivFin (NonI v)).symm k).1)

variable {v T}
theorem gs_iff {A : Type} [CommRing A] [Algebra ℝ A] (x : Fin (Fintype.card (V × Fac v)) → A) : (∀ j, pev (gs v T j) x = 0) ↔
    (∀ i (Z : Fac v), i ∈ Z.1 → x (en v (i, Z)) = 0) ∧ (∀ i Z, T.Adj (.inl i) (.inr Z) → x (en v (i, Z)) = 1) ∧
      ∀ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), (Matrix.of fun s l => x (en v (a s, b l))).det = 0 := by
  have h0 : (∀ j, pev (gs v T j) x = 0) ↔ ∀ q, pev (eqn v T q) x = 0 :=
    ⟨fun h q => by have := h (Fintype.equivFin (EqI v) q); unfold gs at this; rwa [Equiv.symm_apply_apply] at this, fun h j => h _⟩
  rw [h0]
  constructor
  · intro h
    refine ⟨fun i Z hi => ?_, fun i Z ht => ?_, fun a b => ?_⟩
    · have := h (.inl (i, Z))
      simp only [eqn, hi, ite_true] at this
      rwa [pv_X] at this
    · have := h (.inr (.inl (i, Z)))
      simp only [eqn, ht, ite_true] at this
      rw [pv_X1] at this
      exact sub_eq_zero.1 this
    · have := h (.inr (.inr (a, b)))
      simp only [eqn] at this
      rwa [pv_det] at this
  · rintro ⟨h1, h2, h3⟩ (p | p | q)
    · simp only [eqn]
      split_ifs with hp
      · rw [pv_X]; exact h1 p.1 p.2 hp
      · exact pv_0 x
    · simp only [eqn]
      split_ifs with hp
      · rw [pv_X1, sub_eq_zero]; exact h2 p.1 p.2 hp
      · exact pv_0 x
    · simp only [eqn]
      rw [pv_det]; exact h3 q.1 q.2

theorem hs_iff (x : Fin (Fintype.card (V × Fac v)) → ℝ) : (∀ k, 0 < pev (hs v k) x) ↔ ∀ i (Z : Fac v), i ∉ Z.1 → 0 < x (en v (i, Z)) := by
  constructor
  · intro h i Z hi
    have := h (Fintype.equivFin (NonI v) ⟨(i, Z), hi⟩)
    unfold hs at this
    rwa [Equiv.symm_apply_apply, pv_X] at this
  · intro h k
    unfold hs
    rw [pv_X]
    exact h _ _ ((Fintype.equivFin (NonI v)).symm k).2

/-- the solutions over A are the matrices of `Library/LocalStructure/Matrices.lean` -/
theorem pt_iff {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) (c : V × Fac v → ℝ) (x : Fin (Fintype.card (V × Fac v)) → A) :
    ((∀ i, L.π (x i) = c ((en v).symm i)) ∧ ∀ j, pev (gs v T j) x = 0) ↔ Pt L T c (x ∘ en v) := by
  rw [gs_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨fun p => by show L.π (x (en v p)) = _; rw [h0, Equiv.symm_apply_apply], h1, h2, h3⟩
  · intro h
    exact ⟨fun i => by have := h.res ((en v).symm i); rwa [Function.comp, Equiv.apply_symm_apply] at this, h.zero, h.one, h.mins⟩

/-- the real points of the basic set are the normal forms -/
theorem nf_iff (x : Fin (Fintype.card (V × Fac v)) → ℝ) : ((∀ j, pev (gs v T j) x = 0) ∧ ∀ k, 0 < pev (hs v k) x) ↔ x ∘ en v ∈ NF v T := by
  rw [gs_iff, hs_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨h1, h4⟩, (rank_le_iff _ _).2 fun a b => h3 a b, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1.zero, h3, fun a b => (rank_le_iff _ _).1 h2 a b⟩, h1.pos⟩

/-- the normal forms as the points of the basic set -/
noncomputable def nfE : NF v T ≃ₜ BS (gs v T) (hs v) where
  toFun M := ⟨M.1 ∘ (en v).symm, (nf_iff _).2 (by
    have : (M.1 ∘ (en v).symm) ∘ en v = M.1 := by funext p; simp
    rw [this]; exact M.2)⟩
  invFun s := ⟨s.1 ∘ en v, (nf_iff _).1 s.2⟩
  left_inv M := Subtype.ext (by funext p; simp)
  right_inv s := Subtype.ext (by funext p; simp)
  continuous_toFun := by
    refine Continuous.subtype_mk (f := fun M : NF v T => M.1 ∘ (en v).symm) (continuous_pi fun i => ?_) _
    exact (continuous_apply ((en v).symm i)).comp continuous_subtype_val
  continuous_invFun := by
    have h : Continuous fun s : BS (gs v T) (hs v) => s.1 := continuous_subtype_val
    refine Continuous.subtype_mk (f := fun s : BS (gs v T) (hs v) => s.1 ∘ en v) (continuous_pi fun p => ?_) _
    exact (continuous_apply (en v p)).comp h

/-- the functor of a realization w is the functor of the system at its normal form -/
theorem dfd_of (hv : IsPolytope v) (hT : SpanForest T (graph v)) (w : Real v) (M : NF v T) (s : IsSlack w.1 M.1) : Dfd w.1 (gs v T) (nfE M).1 := by
  obtain ⟨k, a, C⟩ := ctx_of M.2.1 s
  obtain ⟨b, z, hb⟩ := frame0 hv
  have hz0 := (C.ind hb).2
  have hP : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (x : Zr (gs v T) (nfE M).1 L), Pt L T M.1 (x.1 ∘ en v) := fun A _ _ L x => (pt_iff L M.1 x.1).1 x.2
  refine ⟨fun A _ _ L x => Fm z (Wm a z)⁻¹ (x.1 ∘ en v), fun A _ _ L => ⟨fun x => fm_real L hb C hz0 (hP A L x), fun x x' e => ?_, fun X hX => ?_⟩, ?_⟩
  · have := fm_inj L hv hT hb C hz0 (hP A L x) (hP A L x') e
    refine Subtype.ext (funext fun i => ?_)
    have := congrFun this ((en v).symm i)
    simpa using this
  · obtain ⟨N, hN, e⟩ := fm_surj L hT hb C hz0 M.2.2.2 hX
    have eN : (N ∘ (en v).symm) ∘ en v = N := by funext p; simp
    refine ⟨⟨N ∘ (en v).symm, (pt_iff L M.1 _).2 (by rw [eN]; exact hN)⟩, ?_⟩
    show Eqv L (Fm z (Wm a z)⁻¹ ((N ∘ (en v).symm) ∘ en v)) X
    rw [eN]; exact e
  · intro A B _ _ _ _ LA LB φ hφ x y hy
    have : (fun i j => φ (Fm z (Wm a z)⁻¹ (x.1 ∘ en v) i j)) = Fm z (Wm a z)⁻¹ (y.1 ∘ en v) := by
      funext i j
      simp [Fm, Matrix.vecMul, dotProduct, map_sum, map_mul, hy]
    rw [this]
    exact (Eqv.equivalence LB V (d + 1)).refl _

end sys

section

variable {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ}
/-- (A') the same with the isolation: near a point of S the equations alone give S -/
theorem sys' (hv : IsPolytope v) : ∃ (n r t : ℕ) (g : Fin r → MvPolynomial (Fin n) ℚ) (h : Fin t → MvPolynomial (Fin n) ℚ) (Θ : Cls v ≃ₜ BS g h),
    (∀ w : Real v, Dfd w.1 g (Θ (cl w)).1) ∧ ∀ s : BS g h, ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin n → ℝ, (∀ i, |x i - s.1 i| < ε) → ∀ k, 0 < pev (h k) x := by
  obtain ⟨T, hT⟩ := exists_forest (graph v)
  obtain ⟨Θ, h1, h2, h3, -⟩ := classes_are_matrices hv hT
  let Θ' : Cls v ≃ₜ NF v T := ⟨Θ, h3.1, h3.2⟩
  refine ⟨_, _, _, gs v T, hs v, Θ'.trans nfE, fun w => dfd_of hv hT w (Θ (cl w)) ((h1 w _).1 rfl), fun s => ?_⟩
  have hp := (hs_iff s.1).1 s.2.2
  obtain ⟨ε, hε, he⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ q : NonI v, ε ≤ s.1 (en v q.1) := by
    by_cases ne : Nonempty (NonI v)
    · obtain ⟨q0, h0⟩ := Finite.exists_min fun q : NonI v => s.1 (en v q.1)
      exact ⟨_, hp _ _ q0.2, h0⟩
    · exact ⟨1, one_pos, fun q => absurd ⟨q⟩ ne⟩
  refine ⟨ε, hε, fun x hx => (hs_iff x).2 fun i Z hi => ?_⟩
  have a1 := (abs_lt.1 (hx (en v (i, Z)))).1
  have a2 := he ⟨(i, Z), hi⟩
  simp only at a2
  linarith

theorem cls_sub (hu : ProjectivelyUnique v) : Subsingleton (Cls v) := ⟨fun c c' => by
  obtain ⟨w, rfl⟩ := cl_surj c
  obtain ⟨w', rfl⟩ := cl_surj c'
  exact cl_eq.2 (PT4.G.proj_trans (PT4.G.proj_symm (hu V w.1 w.2.1 _ w.2.2)) (hu V w'.1 w'.2.1 _ w'.2.2))⟩

/-- (B) THE DEFORMATIONS OF EVERY d-POLYTOPE ARE THE SOLUTIONS OF A SYSTEM OVER ℚ AT A REAL ZERO; the zero is isolated if the polytope is projectively unique -/
theorem only_if (hv : IsPolytope v) : ∃ (n r : ℕ) (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ), (∀ j, pev (g j) c = 0) ∧ Dfd v g c ∧ (ProjectivelyUnique v → IsoZ g c) := by
  obtain ⟨n, r, t, g, h, Θ, h1, h2⟩ := sys' hv
  refine ⟨n, r, g, (Θ (cl (base hv))).1, (Θ (cl (base hv))).2.1, h1 (base hv), fun hu => ⟨(Θ (cl (base hv))).2.1, ?_⟩⟩
  obtain ⟨ε, hε, he⟩ := h2 (Θ (cl (base hv)))
  refine ⟨ε, hε, fun x hx hxe => ?_⟩
  have := cls_sub hu
  let s : BS g h := ⟨x, hx, he x hxe⟩
  have e : Θ.symm s = cl (base hv) := Subsingleton.elim _ _
  have e' : Θ (cl (base hv)) = s := by rw [← e]; exact Θ.apply_symm_apply s
  exact (congrArg Subtype.val e').symm

end

/-! ## 3. Functors on test rings -/

/-- a functor on the test rings: a type for each test ring, a map for each φ over ℝ -/
structure LF where
  obj : ∀ (A : Type) [CommRing A] [Algebra ℝ A], Loc A → Type
  map : ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B), (∀ a, LB.π (φ a) = LA.π a) → obj A LA → obj B LB

/-- isomorphic: bijections that commute with the maps -/
def NIso (F G : LF) : Prop :=
  ∃ f : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), F.obj A L → G.obj A L,
    (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (f A L)) ∧
    ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : F.obj A LA),
      G.map A B LA LB φ hφ (f A LA x) = f B LB (F.map A B LA LB φ hφ x)

/-- the deformation functor of v -/
noncomputable def defF {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : LF := ⟨fun _ _ _ L => Def L v, fun _ _ _ _ _ _ _ _ φ hφ => dmap φ hφ v⟩

/-- the functor of the solutions of g = 0 with reduction c -/
def zrF {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) : LF := ⟨fun _ _ _ L => Zr g c L, fun _ _ _ _ _ _ _ _ φ hφ => zrMap g c φ hφ⟩

theorem Dfd.iso {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {n r : ℕ} {g : Fin r → MvPolynomial (Fin n) ℚ} {c : Fin n → ℝ} (h : Dfd v g c) : NIso (zrF g c) (defF v) := by
  obtain ⟨F, h1, h2⟩ := h
  refine ⟨fun A _ _ L x => Quotient.mk _ ⟨F A L x, (h1 A L).1 x⟩, fun A _ _ L => ⟨fun x x' e => (h1 A L).2.1 x x' (Quotient.exact e), fun D => ?_⟩, fun A B _ _ _ _ LA LB φ hφ x => ?_⟩
  · obtain ⟨X, rfl⟩ := Quotient.exists_rep D
    obtain ⟨x, hx⟩ := (h1 A L).2.2 X.1 X.2
    exact ⟨x, Quotient.sound hx⟩
  · exact Quotient.sound (h2 A B LA LB φ hφ x (zrMap g c φ hφ x) fun _ => rfl)

end PT4.LocSco
