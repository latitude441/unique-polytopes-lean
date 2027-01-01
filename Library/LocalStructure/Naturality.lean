/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.FromSolutions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
NATURALITY IN A. A map φ : A → B of ℝ-algebras over ℝ (π_B ∘ φ = π_A) maps A-realizations to B-realizations and equivalent ones to equivalent ones (`dmap` : Def(A) → Def(B)), maps A-points of the step system to B-points, and
the map of `Library/LocalStructure/FromSolutions.lean` commutes with φ: dmap φ (class of XZ z) = class of XZ (φ ∘ z).
HAND PROOF. Realizations: residues are kept (π_B ∘ φ = π_A), a form α over A with α·X i = 0 gives φ α with (φ α)·(φ X i) = φ(α·X i) = 0. Equivalences: the matrix of g and of g⁻¹ are mapped by φ, their products stay 1; φ(u) has residue
π_A(u) > 0. The map: the value at φ ∘ z of a function of the class is φ of its value at z (φ(p(z)) = p(φ z); uniqueness at φ ∘ z by `Ev.uniq` of `Library/LocalStructure/Evaluation.lean` with `van_pt` of `Library/LocalStructure/FromSolutions.lean`); the columns below the number of columns and all caps
have values, so the lifts of φ ∘ z are φ of the lifts of z where gvecA uses them, and XZ (φ ∘ z) = φ (XZ z) (the chart is a real matrix).
FIDELITY. `dmap` is the functor Def on maps over ℝ; `apt_map` the functor of A-points; `nat_pmap` the naturality square.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
A map A -> B of test rings carries A-realizations to B-realizations and classes to classes (`dmap`), and A-points to B-points (`apt_map`). The map from A-points to classes of `Library/LocalStructure/FromSolutions.lean` respects these maps (`nat_pmap`).
-/

/-! # Local structure: naturality

An extract: this file holds only the declarations that the theorems of this repository use. -/

open scoped Matrix
open Module MvPolynomial PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil
namespace PT4.LocSch

section

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] {LA : Loc A} {LB : Loc B} (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a)
include hφ

theorem pv_map {n : ℕ} (x : Fin n → A) : LB.pv (fun k => φ (x k)) = LA.pv x := by funext k; simp [Loc.pv, hφ]

theorem dot_map {n : ℕ} (x y : Fin n → A) : (fun k => φ (x k)) ⬝ᵥ (fun k => φ (y k)) = φ (x ⬝ᵥ y) := by simp [dotProduct, map_sum, map_mul]

/-- realizations are mapped to realizations -/
theorem areal_map {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {X : V → Fin (d + 1) → A} (hX : AReal LA v X) : AReal LB v fun i k => φ (X i k) := by
  refine ⟨fun i => ?_, fun Z hZ => ?_⟩
  · obtain ⟨ρ, a, b⟩ := hX.res i; exact ⟨ρ, a, by rw [pv_map φ hφ]; exact b⟩
  · obtain ⟨α, a1, a2, a3⟩ := hX.fac Z hZ
    refine ⟨fun k => φ (α k), fun i => ?_, fun i => ?_, fun i hi => ?_⟩
    · rw [pv_map φ hφ]; exact a1 i
    · rw [pv_map φ hφ]; exact a2 i
    · rw [dot_map φ hφ, a3 i hi, map_zero]

/-- equivalences are mapped to equivalences -/
theorem eqv_map {V : Type} {n : ℕ} {X Y : V → Fin n → A} (e : Eqv LA X Y) : Eqv LB (fun i k => φ (X i k)) fun i k => φ (Y i k) := by
  obtain ⟨g, u, hu⟩ := e
  set Mg := LinearMap.toMatrix' g.toLinearMap
  set Mi := LinearMap.toMatrix' g.symm.toLinearMap
  have e1 : Mg * Mi = 1 := by rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]; congr 1; ext x : 1; simp
  have e2 : Mi * Mg = 1 := by rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]; congr 1; ext x : 1; simp
  have f1 : Mg.map φ * Mi.map φ = 1 := by rw [← Matrix.map_mul, e1, Matrix.map_one _ (map_zero _) (map_one _)]
  have f2 : Mi.map φ * Mg.map φ = 1 := by rw [← Matrix.map_mul, e2, Matrix.map_one _ (map_zero _) (map_one _)]
  let gB : (Fin n → B) ≃ₗ[B] (Fin n → B) := LinearEquiv.ofLinear (Matrix.toLin' (Mg.map φ)) (Matrix.toLin' (Mi.map φ))
    (by rw [← Matrix.toLin'_mul, f1, Matrix.toLin'_one]) (by rw [← Matrix.toLin'_mul, f2, Matrix.toLin'_one])
  refine ⟨gB, fun i => φ (u i), fun i => ⟨by rw [hφ]; exact (hu i).1, ?_⟩⟩
  have k := congrArg (fun x : Fin n → A => fun j => φ (x j)) (hu i).2
  try simp only at k
  have gm : g (X i) = Mg *ᵥ X i := by rw [LinearMap.toMatrix'_mulVec]; rfl
  show (Mg.map φ) *ᵥ (fun k => φ (X i k)) = _
  rw [gm] at k
  funext j
  have kj := congrFun k j
  simp only [Pi.smul_apply, smul_eq_mul, map_mul] at kj
  show _ = φ (u i) * φ (Y i j)
  rw [← kj]
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

/-- THE FUNCTOR Def ON MAPS OVER ℝ -/
noncomputable def dmap {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Def LA v → Def LB v :=
  Quotient.map (fun X => ⟨fun i k => φ (X.1 i k), areal_map φ hφ X.2⟩) (fun _ _ e => eqv_map φ hφ e)

theorem aeval_map {I : Type} (z : I → A) (p : MvPolynomial I ℝ) : aeval (fun i => φ (z i)) p = φ (aeval z p) := by
  rw [← MvPolynomial.comp_aeval]; rfl

theorem ev_map {I : Type} {Y : Set (I → ℝ)} {x0 : I → ℝ} {z : I → A} {f : Y → ℝ} {a : A} (h : Ev Y x0 z f a) : Ev Y x0 (fun i => φ (z i)) f (φ a) := by
  obtain ⟨p, q, q0, e, e'⟩ := h
  exact ⟨p, q, q0, e, by rw [aeval_map φ hφ, aeval_map φ hφ, ← map_mul, e']⟩

theorem sideA_map (n : ℕ) (f : ℕ → A) (t : ℕ) (k : Fin 3) : φ (sideA n f t k) = sideA n (fun s => φ (f s)) t k := by
  unfold sideA; split_ifs <;> fin_cases k <;> simp

theorem gvecA_map {κ : Type} (n m : ℕ) (f g : ℕ → A) (E : κ → Fin 5 → A) (v : ZMod n ⊕ ZMod m ⊕ κ) :
    (fun k => φ (gvecA n m f g E v k)) = gvecA n m (fun s => φ (f s)) (fun s => φ (g s)) (fun c k => φ (E c k)) v := by
  rcases v with t | r | c
  · funext k; fin_cases k <;> simp [gvecA, sideA_map φ hφ]
  · funext k; fin_cases k <;> simp [gvecA, sideA_map φ hφ]
  · rfl

omit hφ in
theorem gvecA_congr {C : Type} [CommRing C] {κ : Type} {n m : ℕ} [NeZero n] {f f' g : ℕ → C} {E E' : κ → Fin 5 → C} (hf : ∀ t, t < n → f t = f' t) (hE : ∀ c, E c = E' c) (v : ZMod n ⊕ ZMod m ⊕ κ) :
    gvecA n m f g E v = gvecA n m f' g E' v := by
  rcases v with t | r | c
  · have h1 := hf t.val (ZMod.val_lt t)
    have h0 := hf 0 (Nat.pos_of_neZero n)
    simp only [gvecA, sideA]
    split_ifs with q
    · rw [h1, hf (t.val + 1) q]
    · rw [h1, h0]
  · rfl
  · exact hE c

section

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] [DecidableEq I] [DecidableEq K] {E : ES I K R} {x0 : I → ℝ}
/-- A-points are mapped to B-points -/
theorem apt_map {z : I → A} (hz : APt LA E x0 z) : APt LB E x0 fun i => φ (z i) := by
  refine ⟨fun i => by rw [hφ]; exact hz.res i, fun k => ?_, fun r => ?_⟩
  · have := congrArg φ (hz.ln k); simpa only [map_add, map_intCast] using this
  · have := congrArg φ (hz.sq r); simpa only [map_add, map_mul, map_pow, map_ofNat, map_neg] using this

theorem lift_map {N : ℕ} (h : E.Ok) (h0 : E.Sl x0) {z : I → A} (hz : APt LA E x0 z) :
    (∀ t, t < (lay E N).N1 + (lay E N).S.card + 100 + 1 → liftC E N x0 (fun i => φ (z i)) t = φ (liftC E N x0 z t)) ∧
    ∀ κ j, liftE E N x0 (fun i => φ (z i)) κ j = φ (liftE E N x0 z κ j) := by
  have hz' := apt_map φ hφ hz
  refine ⟨fun t ht => ?_, fun κ j => ?_⟩
  · exact (liftC_ev ((vals (N := N) h h0 hz').1 t ht)).uniq hz'.res (van_pt h0 hz') (ev_map φ hφ (liftC_ev ((vals (N := N) h h0 hz).1 t ht)))
  · exact (liftE_ev ((vals (N := N) h h0 hz').2 κ j)).uniq hz'.res (van_pt h0 hz') (ev_map φ hφ (liftE_ev ((vals (N := N) h h0 hz).2 κ j)))

/-- THE NATURALITY SQUARE: XZ (φ ∘ z) = φ (XZ z) -/
theorem nat_XZ (N : ℕ) (h : E.Ok) (h0 : E.Sl x0) (n0 : E.Nr x0) {z : I → A} (hz : APt LA E x0 z) :
    XZ (N := N) h h0 n0 (fun i => φ (z i)) = fun v k => φ (XZ (N := N) h h0 n0 z v k) := by
  obtain ⟨l1, l2⟩ := lift_map (N := N) φ hφ h h0 hz
  funext v k
  simp only [XZ, XA]
  have hm : (fun k => φ ((Matrix.map (Pm (thC (lay_grid N h h0 n0).1 (lay_grid N h h0 n0).2.1)) (algebraMap ℝ A) *ᵥ
      gvecA ((lay E N).N1 + (lay E N).S.card + 100 + 1) (mm (lay E N).M1) (liftC E N x0 z) (fun k => (k : A)) (liftE E N x0 z) v) k)) =
      Matrix.map (Pm (thC (lay_grid N h h0 n0).1 (lay_grid N h h0 n0).2.1)) (algebraMap ℝ B) *ᵥ (fun k => φ (gvecA ((lay E N).N1 + (lay E N).S.card + 100 + 1) (mm (lay E N).M1) (liftC E N x0 z) (fun k => (k : A)) (liftE E N x0 z) v k)) := by
    funext k; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hk := congrFun hm k
  try simp only at hk
  rw [hk, gvecA_map φ hφ]
  have hG : gvecA ((lay E N).N1 + (lay E N).S.card + 100 + 1) (mm (lay E N).M1) (liftC E N x0 fun i => φ (z i)) (fun k => (k : B)) (liftE E N x0 fun i => φ (z i)) v =
      gvecA ((lay E N).N1 + (lay E N).S.card + 100 + 1) (mm (lay E N).M1) (fun s => φ (liftC E N x0 z s)) (fun s => φ ((s : ℕ) : A)) (fun c k => φ (liftE E N x0 z c k)) v := by
    refine (gvecA_congr (fun t ht => l1 t ht) (fun c => funext fun j => l2 c j) v).trans ?_
    congr 1
    funext s; simp
  rw [hG]

/-- THE MAP OF `Library/LocalStructure/FromSolutions.lean` IS NATURAL IN A -/
theorem nat_pmap (N : ℕ) (h : E.Ok) (h0 : E.Sl x0) (n0 : E.Nr x0) {z : I → A} (hz : APt LA E x0 z) :
    dmap φ hφ _ (pmap (L := LA) (N := N) h h0 n0 ⟨z, hz⟩) = pmap (L := LB) (N := N) h h0 n0 ⟨_, apt_map φ hφ hz⟩ := by
  simp only [pmap, dmap, Quotient.map_mk]
  apply Quotient.sound
  show Eqv LB (fun i k => φ (XZ (N := N) h h0 n0 z i k)) (XZ (N := N) h h0 n0 fun i => φ (z i))
  rw [nat_XZ φ hφ N h h0 n0 hz]
  exact (Eqv.equivalence LB _ _).refl _

end

end

end PT4.LocSch
