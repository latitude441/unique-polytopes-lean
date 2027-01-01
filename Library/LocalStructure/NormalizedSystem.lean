/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Equations
public import Library.LocalStructure.LocalIsomorphism

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let A be a local ℝ-algebra with residue field ℝ.
(1) A solution over A with the residue (x, a) is an A-realization of v: its forms vanish at the vertices of the facets and have the residues a_Z.
(2) Let two solutions be equivalent by g and factors u_i. The form a''_Z ∘ g is 0 on the points of Z, so a''_Z ∘ g = s_Z a'_Z on all points with one s_Z in A (the points of Z and one more point contain d + 1 points
with independent residues). On an edge of T both forms have the same unit as value, so u_i = s_Z. T is connected, so all u_i and all s_Z are one unit u. On the chosen vertices g is the factor u, so g = u, and the vectors agree.
Then the forms agree on all points, so they are equal.
(3) Let X be an A-realization. Scale the points such that the residue of X_i is x_i, and the forms such that the residue of the form of Z is a_Z (a real form that is 0 on a facet is unique up to a factor).
Off the incidences the value at (i, Z) divided by a_Z(x_i) is a unit with residue 1. T is a tree, so there are factors with residue 1 for the points and the forms that make the values on T equal to a_Z(x_i).
The matrix that takes the chosen points to their residues has the residue 1. It gives an equivalent solution of the normalized system.
(4) The map commutes with the homomorphisms, because it only forgets the forms.

=== STATEMENTS
THE NORMALIZED SYSTEM REPRESENTS THE CLASSES OF REALIZATIONS. Let v be a d-polytope, a_Z a supporting form of each facet Z, b a choice of d + 1 vertices with
independent vectors x_i = (1, v_i), and T a spanning tree of the graph of the non-incidences. The normalized system has the unknown vectors x'_i and forms a'_Z and the equations a'_Z(x'_i) = 0
for i ∈ Z, x'_i = x_i for the d + 1 chosen vertices, a'_Z(x'_i) = a_Z(x_i) on the edges of T.


FIDELITY. `Norm v a b T` is a choice of the supporting forms a, of the d + 1 vertices b and of the spanning tree T; `nsys` is the normalized system and `npt` its base point p. The statement `norm_iso` gives a natural bijection from the solutions with the residue p to the classes of A-realizations. The statement does not say which class belongs to a solution; in the proof it is the class of the vectors of the solution.
-/

/-! # Local structure: the normalized system

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module Matrix MvPolynomial
set_option linter.unusedSectionVars false
namespace PT4.Ger

open PT4.LocSch PT4.GConv PT4.LocSco
open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)
open PT4.G (Cls cl base)
open PT4Fin (Eh hom)
variable {V : Type} {d : ℕ}
/-- a normalization of v: supporting forms a, d + 1 vertices b with independent vectors, a spanning tree T of the non-incidences -/
structure Norm (v : V → Fin d → ℝ) (a : Fac v → Fin (d + 1) → ℝ) (b : Fin (d + 1) → V) (T : SimpleGraph (V ⊕ Fac v)) : Prop where
  nn : ∀ Z i, 0 ≤ a Z ⬝ᵥ hz (v i)
  inc : ∀ Z i, a Z ⬝ᵥ hz (v i) = 0 ↔ i ∈ Z.1
  ind : (Matrix.of fun s => hz (v (b s))).det ≠ 0
  sub : T ≤ graph v
  tree : T.IsTree

/-- the unknowns: the coordinates of the vectors and of the forms -/
abbrev Vr (v : V → Fin d → ℝ) : Type := (V ⊕ Fac v) × Fin (d + 1)

/-- the equations: the incidences, the chosen vertices, the edges of the tree -/
abbrev Eq (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Fac v)) : Type :=
  {p : V × Fac v // p.1 ∈ p.2.1} ⊕ (Fin (d + 1) × Fin (d + 1)) ⊕ {p : V × Fac v // T.Adj (.inl p.1) (.inr p.2)}

/-- the value of the unknown form of Z at the unknown vector of i -/
noncomputable def val (v : V → Fin d → ℝ) (Z : Fac v) (i : V) : MvPolynomial (Vr v) ℝ := ∑ k, X (.inr Z, k) * X (.inl i, k)

/-- the normalized system -/
noncomputable def nsys (v : V → Fin d → ℝ) (a : Fac v → Fin (d + 1) → ℝ) (b : Fin (d + 1) → V) (T : SimpleGraph (V ⊕ Fac v)) : Eq v T → MvPolynomial (Vr v) ℝ
  | .inl p => val v p.1.2 p.1.1
  | .inr (.inl q) => X (.inl (b q.1), q.2) - C (hz (v (b q.1)) q.2)
  | .inr (.inr p) => val v p.1.2 p.1.1 - C (a p.1.2 ⬝ᵥ hz (v p.1.1))

/-- its base point: the vectors (1, v_i) and the forms a_Z -/
def npt (v : V → Fin d → ℝ) (a : Fac v → Fin (d + 1) → ℝ) : Vr v → ℝ
  | (.inl i, k) => hz (v i) k
  | (.inr Z, k) => a Z k

variable {v : V → Fin d → ℝ} {a : Fac v → Fin (d + 1) → ℝ} {b : Fin (d + 1) → V} {T : SimpleGraph (V ⊕ Fac v)}
section one

variable {A : Type} [CommRing A] [Algebra ℝ A]
/-- the vectors and the forms of a point -/
def vc (x : Vr v → A) (i : V) : Fin (d + 1) → A := fun k => x (.inl i, k)

def fm (x : Vr v → A) (Z : Fac v) : Fin (d + 1) → A := fun k => x (.inr Z, k)

theorem aeval_val (x : Vr v → A) (Z : Fac v) (i : V) : aeval x (val v Z i) = fm x Z ⬝ᵥ vc x i := by
  simp [val, fm, vc, dotProduct]

theorem nsys_iff (x : Vr v → A) : (∀ e, aeval x (nsys v a b T e) = 0) ↔ (∀ Z i, i ∈ Z.1 → fm x Z ⬝ᵥ vc x i = 0) ∧
    (∀ s, vc x (b s) = fun k => algebraMap ℝ A (hz (v (b s)) k)) ∧ ∀ i Z, T.Adj (.inl i) (.inr Z) → fm x Z ⬝ᵥ vc x i = algebraMap ℝ A (a Z ⬝ᵥ hz (v i)) := by
  constructor
  · intro h
    refine ⟨fun Z i hi => ?_, fun s => funext fun k => ?_, fun i Z ht => ?_⟩
    · have := h (.inl ⟨(i, Z), hi⟩); rwa [nsys, aeval_val] at this
    · have := h (.inr (.inl (s, k))); rw [nsys, map_sub, aeval_X, aeval_C] at this; exact sub_eq_zero.1 this
    · have := h (.inr (.inr ⟨(i, Z), ht⟩)); rw [nsys, map_sub, aeval_val, aeval_C] at this; exact sub_eq_zero.1 this
  · rintro ⟨h1, h2, h3⟩ (⟨⟨i, Z⟩, hi⟩ | ⟨s, k⟩ | ⟨⟨i, Z⟩, ht⟩)
    · rw [nsys, aeval_val]; exact h1 Z i hi
    · rw [nsys, map_sub, aeval_X, aeval_C]; exact sub_eq_zero.2 (congrFun (h2 s) k)
    · rw [nsys, map_sub, aeval_val, aeval_C]; exact sub_eq_zero.2 (h3 i Z ht)

end one

theorem npt_zero (N : Norm v a b T) (e : Eq v T) : aeval (npt v a) (nsys v a b T e) = 0 :=
  (nsys_iff (npt v a)).2 ⟨fun Z i hi => (N.inc Z i).2 hi, fun _ => rfl, fun _ _ _ => rfl⟩ e

variable [Finite V]
/-- the base realization with its slack matrix -/
theorem Norm.ctx (N : Norm v a b T) (hv : IsPolytope v) : Ctx (base hv) (fun p => a p.2 ⬝ᵥ hz (v p.1)) (fun _ => 1) a :=
  ⟨⟨fun i Z hi => (N.inc Z i).2 hi, fun i Z hi => lt_of_le_of_ne (N.nn Z i) fun e => hi ((N.inc Z i).1 e.symm)⟩, fun _ => one_pos, fun i Z => by rw [one_mul]; rfl⟩

theorem Norm.const {α : Type} (N : Norm v a b T) (q : V ⊕ Fac v → α) (hq : ∀ i Z, T.Adj (.inl i) (.inr Z) → q (.inl i) = q (.inr Z)) (x y : V ⊕ Fac v) : q x = q y := by
  have h1 := N.tree.connected x y
  have h2 : ∀ {a b : V ⊕ Fac v}, T.Walk a b → q a = q b := fun p => by
    induction p with
    | nil => rfl
    | cons h _ ih =>
      refine Eq.trans ?_ ih
      rcases graph_cases (N.sub h) with ⟨i, Z, rfl, rfl, -⟩ | ⟨i, Z, rfl, rfl, -⟩
      · exact hq i Z h
      · exact (hq i Z h.symm).symm
  exact h1.elim h2

section two

variable {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A)
/-- the units of A with residue 1 -/
def U1 : Subgroup Aˣ where
  carrier := {x | L.π (x : A) = 1}
  mul_mem' {x y} hx hy := by show L.π ((x * y : Aˣ) : A) = 1; rw [Units.val_mul, map_mul, show L.π (x : A) = 1 from hx, show L.π (y : A) = 1 from hy, one_mul]
  one_mem' := by show L.π ((1 : Aˣ) : A) = 1; simp
  inv_mem' {x} hx := by
    show L.π ((x⁻¹ : Aˣ) : A) = 1
    have e : L.π ((x⁻¹ : Aˣ) : A) * L.π (x : A) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    rwa [show L.π (x : A) = 1 from hx, mul_one] at e

/-- scaling a matrix of units with residue 1 off the incidences to 1 on the tree, by units with residue 1 -/
theorem scale1 (N : Norm v a b T) (M : V → Fac v → A) (hM : ∀ i (Z : Fac v), i ∉ Z.1 → L.π (M i Z) = 1) :
    ∃ (p : V → Aˣ) (q : Fac v → Aˣ), (∀ i, L.π (p i : A) = 1) ∧ (∀ Z, L.π (q Z : A) = 1) ∧ ∀ i Z, T.Adj (.inl i) (.inr Z) → (p i : A) * M i Z * q Z = 1 := by
  classical
  have hun : ∀ i (Z : Fac v), i ∉ Z.1 → ∃ x : U1 L, ((x : Aˣ) : A) = M i Z := fun i Z hi => by
    obtain ⟨x, hx⟩ := L.unit (a := M i Z) (by rw [hM i Z hi]; exact one_ne_zero)
    exact ⟨⟨x, by show L.π (x : A) = 1; rw [hx]; exact hM i Z hi⟩, hx⟩
  let e : V → Fac v → U1 L := fun i Z => if hi : i ∉ Z.1 then (hun i Z hi).choose else 1
  have he : ∀ i (Z : Fac v), i ∉ Z.1 → ((e i Z : Aˣ) : A) = M i Z := fun i Z hi => by
    have : e i Z = (hun i Z hi).choose := dite_eq_left hi
    rw [this]; exact (hun i Z hi).choose_spec
  let co : V ⊕ Fac v → V ⊕ Fac v → Additive (U1 L) := fun x y => match x, y with
    | .inl i, .inr Z => Additive.ofMul (e i Z)
    | .inr Z, .inl i => - Additive.ofMul (e i Z)
    | _, _ => 0
  obtain ⟨r, hr⟩ := potential co (fun x y => by rcases x with x | x <;> rcases y with y | y <;> simp [co]) _ T rfl N.tree.isAcyclic
  refine ⟨fun i => ((r (.inl i)).toMul : U1 L), fun Z => (((r (.inr Z)).toMul⁻¹ : U1 L) : Aˣ), fun i => (r (.inl i)).toMul.2, fun Z => ((r (.inr Z)).toMul⁻¹).2, fun i Z ht => ?_⟩
  have h1 : (r (.inr Z)).toMul = (r (.inl i)).toMul * e i Z := by
    have := hr _ _ ht
    rw [this]; rfl
  have hi : i ∉ Z.1 := (graph_adj i Z).1 (N.sub ht)
  show (((r (.inl i)).toMul : U1 L) : Aˣ).val * M i Z * (((r (.inr Z)).toMul⁻¹ : U1 L) : Aˣ).val = 1
  rw [← he i Z hi, h1, ← Units.val_mul, ← Units.val_mul, ← Subgroup.coe_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl

variable {L}
theorem zl_vc (x : Zl (nsys v a b T) (npt v a) L) (i : V) : L.pv (vc x.1 i) = hz (v i) := funext fun k => x.2.1 (.inl i, k)

theorem zl_fm (x : Zl (nsys v a b T) (npt v a) L) (Z : Fac v) : L.pv (fm x.1 Z) = a Z := funext fun k => x.2.1 (.inr Z, k)

/-- (1) a solution is a realization over A -/
theorem zl_real (N : Norm v a b T) (x : Zl (nsys v a b T) (npt v a) L) : AReal L v (vc x.1) := by
  obtain ⟨h1, -, -⟩ := (nsys_iff x.1).1 x.2.2
  refine ⟨fun i => ⟨1, one_pos, by rw [zl_vc, one_smul]⟩, fun Z hZ => ⟨fm x.1 ⟨Z, hZ⟩, fun i => ?_, fun i => ?_, fun i hi => h1 ⟨Z, hZ⟩ i hi⟩⟩
  · have h := N.nn ⟨Z, hZ⟩ i
    rw [← zl_fm x ⟨Z, hZ⟩] at h; exact h
  · have h := N.inc ⟨Z, hZ⟩ i
    rw [← zl_fm x ⟨Z, hZ⟩] at h; exact h

/-- (2) equivalent solutions are equal -/
theorem zl_inj (hv : IsPolytope v) (N : Norm v a b T) (x y : Zl (nsys v a b T) (npt v a) L) (e : Eqv L (vc x.1) (vc y.1)) : x = y := by
  obtain ⟨g, u, hu⟩ := e
  obtain ⟨x1, x2, x3⟩ := (nsys_iff x.1).1 x.2.2
  obtain ⟨y1, y2, y3⟩ := (nsys_iff y.1).1 y.2.2
  have hX : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ L.pv (vc x.1 i) = ρ • hz ((base hv).1 i) := fun i => ⟨1, one_pos, by rw [zl_vc, one_smul]; rfl⟩
  let G := LinearMap.toMatrix' g.toLinearMap
  have hG : ∀ Z i, (fm y.1 Z ᵥ* G) ⬝ᵥ vc x.1 i = u i * (fm y.1 Z ⬝ᵥ vc y.1 i) := fun Z i => by
    have e1 : g (vc x.1 i) = G *ᵥ vc x.1 i := by rw [LinearMap.toMatrix'_mulVec]; rfl
    rw [← Matrix.dotProduct_mulVec, ← e1, (hu i).2, dotProduct_smul, smul_eq_mul]
  have key : ∀ Z : Fac v, ∃ s : A, ∀ i, u i * (fm y.1 Z ⬝ᵥ vc y.1 i) = s * (fm x.1 Z ⬝ᵥ vc x.1 i) := fun Z => by
    obtain ⟨i0, h0⟩ := (Set.ne_univ_iff_exists_notMem Z.1).1 Z.2.2.1
    obtain ⟨s, hs⟩ := prop_fac L hv (N.ctx hv) hX Z h0 (fm x.1 Z) (fm y.1 Z ᵥ* G) (fun i hi => x1 Z i hi)
      (fun i hi => by rw [hG, y1 Z i hi, mul_zero]) (L.unit (by rw [pv_dot, zl_fm, zl_vc]; exact fun q => h0 ((N.inc Z i0).1 q)))
    exact ⟨s, fun i => by rw [← hG, hs]⟩
  choose s hs using key
  have hc := N.const (Sum.elim u s) fun i Z ht => by
    have h := hs Z i
    rw [x3 i Z ht, y3 i Z ht] at h
    refine (IsUnit.mul_left_inj ?_).1 h
    exact (isUnit_iff_ne_zero.2 fun q => (graph_adj i Z).1 (N.sub ht) ((N.inc Z i).1 q)).map (algebraMap ℝ A)
  -- g is one factor
  have hb : ∀ β : Fin (d + 1) → A, (∀ s, β ⬝ᵥ vc x.1 (b s) = 0) → β = 0 := fun β hβ => kill L (fun s => vc x.1 (b s)) (by
    rw [show (Matrix.of fun s => L.pv (vc x.1 (b s))) = Matrix.of fun s => hz (v (b s)) from by congr 1; funext s; exact zl_vc x _]; exact N.ind) β hβ
  have g1 : ∀ m, G m = u (b 0) • (Pi.single m 1 : Fin (d + 1) → A) := fun m => sub_eq_zero.1 (hb _ fun t => by
    have h1 : g (vc x.1 (b t)) = G *ᵥ vc x.1 (b t) := by rw [LinearMap.toMatrix'_mulVec]; rfl
    have h2 := congrFun ((h1.symm.trans (hu (b t)).2)) m
    rw [y2, ← x2, show u (b t) = u (b 0) from hc (.inl (b t)) (.inl (b 0))] at h2
    rw [sub_dotProduct, smul_dotProduct, single_one_dotProduct]
    exact sub_eq_zero.2 h2)
  have hv' : ∀ i, vc x.1 i = vc y.1 i := fun i => by
    have h1 : g (vc x.1 i) = G *ᵥ vc x.1 i := by rw [LinearMap.toMatrix'_mulVec]; rfl
    have h2 := h1.symm.trans (hu i).2
    funext m
    have h3 := congrFun h2 m
    rw [show u i = u (b 0) from hc (.inl i) (.inl (b 0))] at h3
    have h4 : (G *ᵥ vc x.1 i) m = u (b 0) * vc x.1 i m := by
      show G m ⬝ᵥ vc x.1 i = _
      rw [g1, smul_dotProduct, single_one_dotProduct, smul_eq_mul]
    rw [h4] at h3
    exact (L.unit (hu (b 0)).1.ne').mul_left_cancel h3
  have hf' : ∀ Z, fm x.1 Z = fm y.1 Z := fun Z => sub_eq_zero.1 (hb _ fun t => by
    have h := hs Z (b t)
    rw [show u (b t) = u (b 0) from hc (.inl (b t)) (.inl (b 0)), show s Z = u (b 0) from hc (.inr Z) (.inl (b 0))] at h
    rw [sub_dotProduct, sub_eq_zero]
    have h' := (L.unit (hu (b 0)).1.ne').mul_left_cancel h
    rw [← hv'] at h'
    exact h'.symm)
  refine Subtype.ext (funext ?_)
  rintro ⟨i | Z, k⟩
  · exact congrFun (hv' i) k
  · exact congrFun (hf' Z) k

/-- a real form that is 0 on a facet and not 0 at one more vertex is a multiple of the given form -/
theorem real_form (hv : IsPolytope v) (N : Norm v a b T) (Z : Fac v) (α : Fin (d + 1) → ℝ) (h : ∀ i, α ⬝ᵥ hz (v i) = 0 ↔ i ∈ Z.1) : ∃ t : ℝ, t ≠ 0 ∧ α = t • a Z := by
  obtain ⟨i0, h0⟩ := (Set.ne_univ_iff_exists_notMem Z.1).1 Z.2.2.1
  have pvR : ∀ y : Fin (d + 1) → ℝ, locR.pv y = y := fun y => rfl
  obtain ⟨t, ht⟩ := prop_fac locR hv (N.ctx hv) (X := fun i => hz (v i)) (fun i => ⟨1, one_pos, by rw [pvR, one_smul]; rfl⟩) Z h0 (a Z) α (fun i hi => (N.inc Z i).2 hi)
    (fun i hi => (h i).2 hi) (isUnit_iff_ne_zero.2 fun q => h0 ((N.inc Z i0).1 q))
  refine ⟨t, fun q => h0 ((h i0).1 (by rw [ht, q, zero_mul])), sub_eq_zero.1 (kill locR (fun s => hz (v (b s))) N.ind _ fun s => ?_)⟩
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, ht, sub_self]

/-- (3) each realization is equivalent to a solution -/
theorem zl_surj (hv : IsPolytope v) (N : Norm v a b T) {X : V → Fin (d + 1) → A} (hX : AReal L v X) : ∃ x : Zl (nsys v a b T) (npt v a) L, Eqv L (vc x.1) X := by
  choose ρ hρ eρ using hX.res
  choose α a1 a2 a3 using fun Z : Fac v => hX.fac Z.1 Z.2
  choose t t0 ht using fun Z => real_form hv N Z (L.pv (α Z)) (a2 Z)
  -- the residues are x and a
  let X1 : V → Fin (d + 1) → A := fun i => algebraMap ℝ A (ρ i)⁻¹ • X i
  let α1 : Fac v → Fin (d + 1) → A := fun Z => algebraMap ℝ A (t Z)⁻¹ • α Z
  have rX1 : ∀ i, L.pv (X1 i) = hz (v i) := fun i => by
    funext k
    show L.π (algebraMap ℝ A (ρ i)⁻¹ * X i k) = _
    have := congrFun (eρ i) k
    rw [map_mul, show L.π (X i k) = ρ i * hz (v i) k from this, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, inv_mul_cancel_left₀ (hρ i).ne']
  have rα1 : ∀ Z, L.pv (α1 Z) = a Z := fun Z => by
    funext k
    show L.π (algebraMap ℝ A (t Z)⁻¹ * α Z k) = _
    have := congrFun (ht Z) k
    rw [map_mul, show L.π (α Z k) = t Z * a Z k from this, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, inv_mul_cancel_left₀ (t0 Z)]
  have z1 : ∀ Z i, i ∈ Z.1 → α1 Z ⬝ᵥ X1 i = 0 := fun Z i hi => by
    show (algebraMap ℝ A (t Z)⁻¹ • α Z) ⬝ᵥ (algebraMap ℝ A (ρ i)⁻¹ • X i) = 0
    rw [smul_dotProduct, dotProduct_smul, a3 Z i hi, smul_zero, smul_zero]
  have hne : ∀ i (Z : Fac v), i ∉ Z.1 → a Z ⬝ᵥ hz (v i) ≠ 0 := fun i Z hi q => hi ((N.inc Z i).1 q)
  obtain ⟨p, q, hp, hq, h1⟩ := scale1 L N (fun i Z => (α1 Z ⬝ᵥ X1 i) * algebraMap ℝ A (a Z ⬝ᵥ hz (v i))⁻¹) fun i Z hi => by
    rw [map_mul, pv_dot, rX1, rα1, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, mul_inv_cancel₀ (hne i Z hi)]
  -- the matrix that takes the chosen points to their residues
  let P : Matrix (Fin (d + 1)) (Fin (d + 1)) A := Matrix.of fun s => (p (b s) : A) • X1 (b s)
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun s => hz (v (b s))
  have rp : ∀ i, L.pv ((p i : A) • X1 i) = hz (v i) := fun i => by
    funext k
    show L.π ((p i : A) * X1 i k) = _
    rw [map_mul, hp, one_mul]; exact congrFun (rX1 i) k
  have rq : ∀ Z, L.pv ((q Z : A) • α1 Z) = a Z := fun Z => by
    funext k
    show L.π ((q Z : A) * α1 Z k) = _
    rw [map_mul, hq, one_mul]; exact congrFun (rα1 Z) k
  have rP : P.map L.π = B := by ext s k; exact congrFun (rp (b s)) k
  have hP : IsUnit P.det := unit_det L _ (by rw [rP]; exact N.ind)
  have hB : IsUnit (B.map (algebraMap ℝ A)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact (isUnit_iff_ne_zero.2 N.ind).map _
  let S := P⁻¹ * B.map (algebraMap ℝ A)
  have hS : IsUnit S.det := by rw [Matrix.det_mul]; exact ((Matrix.isUnit_nonsing_inv_det_iff).2 hP).mul hB
  have rS : S.map L.π = 1 := by
    have h1 : P * S = B.map (algebraMap ℝ A) := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.one_mul]
    have h2 := congrArg (fun M => M.map L.π) h1
    rw [Matrix.map_mul, rP, map_alg] at h2
    have h3 := congrArg (fun M => B⁻¹ * M) h2
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 N.ind), Matrix.one_mul] at h3
  have rS' : S⁻¹.map L.π = 1 := by
    have h2 := congrArg (fun M => M.map L.π) (Matrix.mul_nonsing_inv _ hS)
    rwa [Matrix.map_mul, rS, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h2
  let x : Vr v → A := fun s => match s with
    | (.inl i, k) => (((p i : A) • X1 i) ᵥ* S) k
    | (.inr Z, k) => (S⁻¹ *ᵥ ((q Z : A) • α1 Z)) k
  have vx : ∀ i, vc x i = ((p i : A) • X1 i) ᵥ* S := fun _ => rfl
  have fx : ∀ Z, fm x Z = S⁻¹ *ᵥ ((q Z : A) • α1 Z) := fun _ => rfl
  have vl : ∀ Z i, fm x Z ⬝ᵥ vc x i = (p i : A) * (α1 Z ⬝ᵥ X1 i) * q Z := fun Z i => by
    rw [vx, fx, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS, Matrix.one_mulVec, smul_dotProduct, dotProduct_smul, dotProduct_comm (X1 i),
      smul_eq_mul, smul_eq_mul]; ring
  refine ⟨⟨x, ?_, (nsys_iff x).2 ⟨fun Z i hi => by rw [vl, z1 Z i hi, mul_zero, zero_mul], fun s => ?_, fun i Z hT => ?_⟩⟩, ?_⟩
  · rintro ⟨i | Z, k⟩
    · have : L.pv (((p i : A) • X1 i) ᵥ* S) = hz (v i) := by rw [PT4.LocSco.pv_vecMul, rp, rS, Matrix.vecMul_one]
      exact congrFun this k
    · have : L.pv (S⁻¹ *ᵥ ((q Z : A) • α1 Z)) = a Z := by
        rw [← Matrix.vecMul_transpose, PT4.LocSco.pv_vecMul, rq]
        show a Z ᵥ* (S⁻¹.map L.π)ᵀ = a Z
        rw [rS', Matrix.transpose_one, Matrix.vecMul_one]
      exact congrFun this k
  · rw [vx]
    have h1 : P * S = B.map (algebraMap ℝ A) := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.one_mul]
    funext k
    exact congrFun (congrFun h1 s) k
  · have hi : i ∉ Z.1 := (graph_adj i Z).1 (N.sub hT)
    have h2 := h1 i Z hT
    have h3 : algebraMap ℝ A (a Z ⬝ᵥ hz (v i))⁻¹ * algebraMap ℝ A (a Z ⬝ᵥ hz (v i)) = 1 := by rw [← map_mul, inv_mul_cancel₀ (hne i Z hi), map_one]
    rw [vl]
    linear_combination algebraMap ℝ A (a Z ⬝ᵥ hz (v i)) * h2 - (p i : A) * (α1 Z ⬝ᵥ X1 i) * q Z * h3
  · refine (Eqv.equivalence L V (d + 1)).symm ⟨gm S hS, fun i => algebraMap ℝ A (ρ i) * ((p i)⁻¹ : Aˣ), fun i => ⟨?_, ?_⟩⟩
    · have e : L.π (((p i)⁻¹ : Aˣ) : A) = 1 := by
        have : L.π (((p i)⁻¹ : Aˣ) : A) * L.π (p i : A) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
        rwa [hp, mul_one] at this
      rw [map_mul, e, mul_one, AlgHom.commutes]; exact hρ i
    · show gm S hS (X i) = _ • vc x i
      rw [gm_val, vx, Matrix.smul_vecMul, smul_smul, mul_assoc, Units.inv_mul, mul_one]
      have h3 : algebraMap ℝ A (ρ i) • X1 i = X i := by
        show algebraMap ℝ A (ρ i) • (algebraMap ℝ A (ρ i)⁻¹ • X i) = X i
        rw [smul_smul, ← map_mul, mul_inv_cancel₀ (hρ i).ne', map_one, one_smul]
      rw [← Matrix.smul_vecMul, h3]

end two

/-- THE NORMALIZED SYSTEM REPRESENTS THE CLASSES OF REALIZATIONS OVER ALL TEST RINGS
Printed words: "Let P be a 4-polytope that is not a pyramid, with a choice of the five vertices and of the tree. The solutions over A of the normalized system with the residue p correspond bijectively and naturally to the classes of A-realizations of P."
HAND PROOF. See the heading, (1) to (4).
FIDELITY. Here d is any dimension. The choice is the hypothesis `Norm v a b T`; it includes that the tree spans all vertices and facets, so "not a pyramid" is not needed again. The printed lemma adds that the class of a solution is the class of its
vectors. The map of the proof is this one, but the statement here does not say it. -/
theorem norm_iso (hv : IsPolytope v) (N : Norm v a b T) : ∃ f : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zl (nsys v a b T) (npt v a) L → Def L v,
    (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (f A L)) ∧
    ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zl (nsys v a b T) (npt v a) LA),
      dmap φ hφ v (f A LA x) = f B LB (zlMap (nsys v a b T) (npt v a) φ hφ x) := by
  refine ⟨fun A _ _ L x => Quotient.mk _ ⟨vc x.1, zl_real N x⟩, fun A _ _ L => ⟨fun x y e => zl_inj hv N x y (Quotient.exact e), fun D => ?_⟩, fun A B _ _ _ _ LA LB φ hφ x => rfl⟩
  obtain ⟨X, rfl⟩ := Quotient.exists_rep D
  obtain ⟨x, hx⟩ := zl_surj hv N X.2
  exact ⟨x, Quotient.sound hx⟩

end PT4.Ger
