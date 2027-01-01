/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.TestRings
public import Library.LocalStructure.Helpers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE ENGINE OVER A LOCAL ALGEBRA A WITH RESIDUE FIELD ℝ. Columns, rows and caps over A whose residues are those of a grid with caps, and whose rim values vanish over A: their vectors give an A-realization (`AReal` of `Library/LocalStructure/TestRings.lean`) of the polytope of the grid.
HAND PROOF. (1) `cellA`: at a cell (t, r) the form tA(fA t, gA r) = (1, a, a^2, b, b^2) kills the sides at the cell over A: a side (x - f i)(x - f (i+1)) is 0 at x = f t if t = i or t = i + 1 (pure algebra, no inverse);
the rows the same; a cap by the hypothesis RimA (its rim value vanishes over A).
(2) `liftA`: each extreme form φ ≥ 0 of the real vectors is k T(p, q) with (p, q) a cell, or a point (1-θ) cell1 + θ cell2 of a grid edge at which one cap c is 0 (`extreme` of `Library/Classes/Lattice.lean`). For a cell take k tA. For the edge point take
θA = a1 / (a1 - a2), a_j the value of the cell form j at the cap c over A: a1 - a2 has residue F1 - F2 ≠ 0, so it is a unit, the residue of θA is θ, and (1-θA) a1 + θA a2 = 0. The sides and rows that φ kills are killed by both cells
(sum of two terms ≥ 0), so by (1) over A; no other cap is killed (conditions nb0, nb of the grid).
(3) `areal_lift`: with the real chart g v = ρ v θ(1, q v) put X v = P G v over A, P the matrix of θ⁻¹ followed by the coordinates. By cone induction (`cone_ind` of `Library/Classes/Cone.lean`) each facet Z is the zero set of an extreme form φ; its lift w gives
the form α = w Q (Q = P⁻¹) over A with α·X v = w·G v = 0 on Z, and its residue is a positive multiple of the supporting form of Z.
FIDELITY. `gvecA` is `gvec` of `Library/Classes/Lattice.lean` with entries in A; `RimA` asks that each rim value that is 0 over ℝ be 0 over A. `engineA` is for every grid with caps of the engine and every lift of its columns and caps; the polytope is Qc of
`Library/LocalStructure/Helpers.lean`, the vertex set is its vertex set.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
Let G be a grid polytope of `Library/LocalStructure/Helpers.lean` with columns, rows and caps. Let the columns and the caps have lifts over a test ring A, such that each value of a cap that is 0 at a cell over R is also 0 at this cell over A (`RimA`). Then each extreme linear form of G lifts to a form over A with the same zeros (`liftA`), and the vectors made from the lifts are an A-realization of the polytope (`areal_lift`).
-/

/-! # Local structure: engine

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.LocSch

export PT4.Red (T)

end PT4.LocSch

open Module Matrix PT4.Red PT4.Arith PT4.Cls PT4.Nil
namespace PT4.LocSch

section

variable {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A)
/-- the side vector over A -/
def sideA (n : ℕ) (f : ℕ → A) (t : ℕ) : Fin 3 → A :=
  if t + 1 < n then ![f t * f (t + 1), -(f t + f (t + 1)), 1] else ![-(f t * f 0), f t + f 0, -1]

/-- the vectors over A: columns f, rows g, caps E -/
def gvecA {κ : Type} (n m : ℕ) (f g : ℕ → A) (E : κ → Fin 5 → A) : ZMod n ⊕ ZMod m ⊕ κ → Fin 5 → A
  | .inl t => ![sideA n f t.val 0, sideA n f t.val 1, sideA n f t.val 2, 0, 0]
  | .inr (.inl r) => ![sideA m g r.val 0, 0, 0, sideA m g r.val 1, sideA m g r.val 2]
  | .inr (.inr c) => E c

/-- the form of a cell over A -/
def tA (a b : A) : Fin 5 → A := ![1, a, a ^ 2, b, b ^ 2]

theorem tA_dot (a b : A) (x : Fin 5 → A) : tA a b ⬝ᵥ x = x 0 + a * x 1 + a ^ 2 * x 2 + b * x 3 + b ^ 2 * x 4 := by
  simp [tA, dotProduct, Fin.sum_univ_five]

variable {L}
theorem pi_side {n : ℕ} {f : ℕ → A} {f0 : ℕ → ℝ} (hf : ∀ t, L.π (f t) = f0 t) (t : ℕ) (k : Fin 3) : L.π (sideA n f t k) = side n f0 t k := by
  unfold sideA side; split_ifs <;> fin_cases k <;> simp [hf]

theorem pv_gvecA {κ : Type} {n m : ℕ} {f g : ℕ → A} {E : κ → Fin 5 → A} {f0 g0 : ℕ → ℝ} {E0 : κ → Ell} (hf : ∀ t, L.π (f t) = f0 t) (hg : ∀ t, L.π (g t) = g0 t) (hE : ∀ c, L.pv (E c) = (E0 c).vec)
    (v : ZMod n ⊕ ZMod m ⊕ κ) : L.pv (gvecA n m f g E v) = gvec n m f0 g0 E0 v := by
  rcases v with t | r | c
  · funext k; fin_cases k <;> simp [Loc.pv, gvecA, gvec, pi_side hf]
  · funext k; fin_cases k <;> simp [Loc.pv, gvecA, gvec, pi_side hg]
  · exact hE c

theorem tdot {a b : A} {a0 b0 : ℝ} (ha : L.π a = a0) (hb : L.π b = b0) (x : Fin 5 → ℝ) : T (pt a0) (pt b0) x = L.pv (tA a b) ⬝ᵥ x := by
  simp [T, pt, tA, Loc.pv, dotProduct, Fin.sum_univ_five, ha, hb]

theorem pv_comb (a b : A) (u u' : Fin 5 → A) : L.pv (a • u + b • u') = L.π a • L.pv u + L.π b • L.pv u' := by
  funext j; simp [Loc.pv]

theorem pv_smulR (k : ℝ) (u : Fin 5 → A) : L.pv (algebraMap ℝ A k • u) = k • L.pv u := by
  funext j; simp [Loc.pv]

/-- a side over A at a cell -/
theorem sideA_zero {n : ℕ} (f : ℕ → A) {i t : ℕ} (ht : t < n) (hc : t = i ∨ t = i + 1 ∨ (t = 0 ∧ i + 1 = n)) :
    sideA n f i 0 + f t * sideA n f i 1 + f t ^ 2 * sideA n f i 2 = 0 := by
  unfold sideA
  by_cases q : i + 1 < n
  · simp only [q, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases hc with rfl | rfl | ⟨-, k⟩
    · ring
    · ring
    · omega
  · simp only [q, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases hc with rfl | rfl | ⟨rfl, -⟩
    · ring
    · omega
    · ring

/-- the condition on the caps over A: each rim value that is 0 over ℝ is 0 over A -/
def RimA {κ : Type} (n m : ℕ) (f g : ℕ → A) (E : κ → Fin 5 → A) (f0 g0 : ℕ → ℝ) (E0 : κ → Ell) : Prop :=
  ∀ c t r, t < n → r < m → (E0 c).F (f0 t) (g0 r) = 0 → tA (f t) (g r) ⬝ᵥ E c = 0

section

variable {κ : Type} {n m : ℕ} [NeZero n] [NeZero m] {f g : ℕ → A} {E : κ → Fin 5 → A} {f0 g0 : ℕ → ℝ} {E0 : κ → Ell}
/-- AT A CELL THE FORM OVER A KILLS ALL VECTORS THAT THE REAL FORM KILLS -/
theorem cellA (G : Grid n m f0 g0 E0) (R : RimA n m f g E f0 g0 E0) {t r : ℕ} (ht : t < n) (hr : r < m) (v : ZMod n ⊕ ZMod m ⊕ κ)
    (h : T (pt (f0 t)) (pt (g0 r)) (gvec n m f0 g0 E0 v) = 0) : tA (f t) (g r) ⬝ᵥ gvecA n m f g E v = 0 := by
  rcases v with i | j | c
  · rw [T_A] at h
    have c := (sv_pt G.hf G.hn (ZMod.val_lt i) ht).2.1 h
    have := sideA_zero f ht c
    rw [tA_dot]
    simp only [gvecA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination this
  · rw [T_B] at h
    have c := (sv_pt G.hg G.hm (ZMod.val_lt j) hr).2.1 h
    have := sideA_zero g hr c
    rw [tA_dot]
    simp only [gvecA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination this
  · rw [T_C, T_vec] at h
    exact R c t r ht hr h

/-- EACH EXTREME FORM HAS A LIFT OVER A THAT KILLS THE SAME VECTORS -/
theorem liftA (G : Grid n m f0 g0 E0) (R : RimA n m f g E f0 g0 E0) (hf : ∀ t, L.π (f t) = f0 t) (hg : ∀ t, L.π (g t) = g0 t) (hE : ∀ c, L.pv (E c) = (E0 c).vec)
    (φ : Dual ℝ (Fin 5 → ℝ)) (h0 : φ ≠ 0) (h : ∀ v, 0 ≤ φ (gvec n m f0 g0 E0 v))
    (hr : ∀ D : Dual ℝ (Fin 5 → ℝ), (∀ v, φ (gvec n m f0 g0 E0 v) = 0 → D (gvec n m f0 g0 E0 v) = 0) → ∃ c : ℝ, D = c • φ) :
    ∃ w : Fin 5 → A, (∀ x, φ x = L.pv w ⬝ᵥ x) ∧ ∀ v, φ (gvec n m f0 g0 E0 v) = 0 → w ⬝ᵥ gvecA n m f g E v = 0 := by
  obtain ⟨k, p, q, k0, e⟩ := norm_form G h0 h
  have val : ∀ x, φ x = k * T p q x := fun v => by rw [e]; rfl
  have nn : ∀ v, 0 ≤ T p q (gvec n m f0 g0 E0 v) := fun v => nonneg_of_mul_nonneg_right (by rw [← val]; exact h v) k0
  have z : ∀ v, φ (gvec n m f0 g0 E0 v) = 0 ↔ T p q (gvec n m f0 g0 E0 v) = 0 := fun v => by rw [val, mul_eq_zero]; exact ⟨fun x => x.resolve_left k0.ne', Or.inr⟩
  have hp : PG n f0 p := fun t ht => by have := nn (.inl (t : ZMod n)); rwa [T_A, ZMod.val_natCast_of_lt ht] at this
  have hq : PG m g0 q := fun t ht => by have := nn (.inr (.inl (t : ZMod m))); rwa [T_B, ZMod.val_natCast_of_lt ht] at this
  have rk : Rk n m f0 g0 E0 p q := by
    intro D hD
    obtain ⟨c, hc⟩ := hr D fun v x => hD v ((z v).1 x)
    exact ⟨c * k, by rw [hc, e, smul_smul]⟩
  suffices H : ∃ w : Fin 5 → A, (∀ x, T p q x = L.pv w ⬝ᵥ x) ∧ ∀ v, T p q (gvec n m f0 g0 E0 v) = 0 → w ⬝ᵥ gvecA n m f g E v = 0 by
    obtain ⟨w, a, b⟩ := H
    refine ⟨algebraMap ℝ A k • w, fun x => ?_, fun v hv => ?_⟩
    · rw [val, a, pv_smulR, smul_dotProduct, smul_eq_mul]
    · rw [smul_dotProduct, b v ((z v).1 hv), smul_zero]
  rcases extreme G hp hq rk with ⟨t, r, ht, hr', ep, eq⟩ | ⟨t, r, t', r', θ, c, ht, hr', ht', hr'', h1, h2, h3, h4, h5, t0, t1, ex, e0, ne⟩
  · refine ⟨tA (f t) (g r), fun x => ?_, fun v hv => ?_⟩
    · rw [ep, eq]; exact tdot (hf t) (hg r) x
    · rw [ep, eq] at hv; exact cellA G R ht hr' v hv
  · set a1 := tA (f t) (g r) ⬝ᵥ E c with ha1
    set a2 := tA (f t') (g r') ⬝ᵥ E c with ha2
    have p1 : L.π a1 = (E0 c).F (f0 t) (g0 r) := by rw [ha1, pv_dot, hE, ← tdot (hf t) (hg r), T_vec]
    have p2 : L.π a2 = (E0 c).F (f0 t') (g0 r') := by rw [ha2, pv_dot, hE, ← tdot (hf t') (hg r'), T_vec]
    have d : (E0 c).F (f0 t) (g0 r) - (E0 c).F (f0 t') (g0 r') ≠ 0 := sub_ne_zero.2 ne
    have hd : IsUnit (a1 - a2) := L.unit (by rw [map_sub, p1, p2]; exact d)
    set θA := a1 * Ring.inverse (a1 - a2) with hθA
    have m1 : θA * (a1 - a2) = a1 := by rw [hθA, mul_assoc, Ring.inverse_mul_cancel _ hd, mul_one]
    have hθ : (1 - θA) * a1 + θA * a2 = 0 := by linear_combination (-1 : A) * m1
    have πθ : L.π θA = θ := by
      have m2 := congrArg L.π m1
      rw [map_mul, map_sub, p1, p2] at m2
      apply mul_right_cancel₀ d
      linear_combination m2 + e0
    -- a sum of two terms ≥ 0 that is 0
    have sum0 : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (1 - θ) * a + θ * b = 0 → a = 0 ∧ b = 0 := by
      intro a b ha hb x
      have x1 := mul_nonneg (by linarith : 0 ≤ 1 - θ) ha
      have x2 := mul_nonneg t0.le hb
      exact ⟨(mul_eq_zero.1 (le_antisymm (by linarith) x1)).resolve_left (by linarith), (mul_eq_zero.1 (le_antisymm (by linarith) x2)).resolve_left t0.ne'⟩
    have both : ∀ v, T (pt (f0 t)) (pt (g0 r)) (gvec n m f0 g0 E0 v) = 0 → T (pt (f0 t')) (pt (g0 r')) (gvec n m f0 g0 E0 v) = 0 →
        ((1 - θA) • tA (f t) (g r) + θA • tA (f t') (g r')) ⬝ᵥ gvecA n m f g E v = 0 := by
      intro v x y
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, cellA G R ht hr' v x, cellA G R ht' hr'' v y, smul_zero, smul_zero, add_zero]
    refine ⟨(1 - θA) • tA (f t) (g r) + θA • tA (f t') (g r'), fun x => ?_, ?_⟩
    · rw [ex x, pv_comb, add_dotProduct, smul_dotProduct, smul_dotProduct, ← tdot (hf t) (hg r), ← tdot (hf t') (hg r'), map_sub, map_one, πθ, smul_eq_mul, smul_eq_mul]
    rintro (i | j | c') hv
    · rw [ex] at hv
      obtain ⟨x, y⟩ := sum0 (by rw [T_A]; exact (sv_pt G.hf G.hn (ZMod.val_lt i) ht).1) (by rw [T_A]; exact (sv_pt G.hf G.hn (ZMod.val_lt i) ht').1) hv
      exact both _ x y
    · rw [ex] at hv
      obtain ⟨x, y⟩ := sum0 (by rw [T_B]; exact (sv_pt G.hg G.hm (ZMod.val_lt j) hr').1) (by rw [T_B]; exact (sv_pt G.hg G.hm (ZMod.val_lt j) hr'').1) hv
      exact both _ x y
    · by_cases hcc : c = c'
      · subst hcc
        show ((1 - θA) • tA (f t) (g r) + θA • tA (f t') (g r')) ⬝ᵥ E c = 0
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← ha1, ← ha2]
        exact hθ
      · exfalso
        rw [ex] at hv
        simp only [T_C, T_vec] at hv
        rcases lt_trichotomy ((E0 c).F (f0 t) (g0 r)) 0 with x | x | x
        · have a := G.nb0 c c' hcc t r ht hr' x
          have b := G.nb c c' hcc t t' r r' ht ht' hr' hr'' h1 h2 h3 h4 h5 x
          exact a.ne' (sum0 a.le b hv).1
        · rw [x, mul_zero, zero_add, mul_eq_zero] at e0
          exact absurd (x.trans (e0.resolve_left t0.ne').symm) ne
        · have y : (E0 c).F (f0 t') (g0 r') < 0 := by
            by_contra k
            have := mul_pos (sub_pos.2 t1) x
            have := mul_nonneg t0.le (not_lt.1 k)
            linarith
          have a := G.nb0 c c' hcc t' r' ht' hr'' y
          have b := G.nb c c' hcc t' t r' r ht' ht hr'' hr' h2 h1 h4 h3 (h5.imp Eq.symm Eq.symm) y
          exact a.ne' (sum0 b a.le hv).2

end

/-! ## The chart over A -/

/-- (a, x) ↦ (a, x) as a vector of length d + 1 -/
def consL (d : ℕ) : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun p := Fin.cons p.1 p.2
  map_add' p p' := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c p := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- the inverse -/
def unconsL (d : ℕ) : (Fin (d + 1) → ℝ) →ₗ[ℝ] (ℝ × (Fin d → ℝ)) where
  toFun x := (x 0, Fin.tail x)
  map_add' x y := rfl
  map_smul' c x := rfl

theorem uncons_cons {d : ℕ} (p : ℝ × (Fin d → ℝ)) : unconsL d (consL d p) = p := by
  show ((Fin.cons p.1 p.2 : Fin (d + 1) → ℝ) 0, Fin.tail (Fin.cons p.1 p.2 : Fin (d + 1) → ℝ)) = p
  simp

/-- the matrix P of the chart and its inverse Q -/
noncomputable def Pm {d : ℕ} (θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := LinearMap.toMatrix' (consL d ∘ₗ θ.symm.toLinearMap)

noncomputable def Qm {d : ℕ} (θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := LinearMap.toMatrix' (θ.toLinearMap ∘ₗ unconsL d)

theorem QP {d : ℕ} (θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) : Qm θ * Pm θ = 1 := by
  rw [Qm, Pm, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
  congr 1
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, uncons_cons, LinearEquiv.apply_symm_apply, LinearMap.id_apply]

theorem pv_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → A) : L.pv (M.map (algebraMap ℝ A) *ᵥ x) = M *ᵥ L.pv x := by
  funext i; simp [Loc.pv, Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem pv_vecMul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → A) : L.pv (x ᵥ* M.map (algebraMap ℝ A)) = L.pv x ᵥ* M := by
  funext i; simp [Loc.pv, Matrix.vecMul, dotProduct, map_sum, map_mul]

/-- LIFTS OF THE EXTREME FORMS GIVE AN A-REALIZATION -/
theorem areal_lift {V : Type} [Finite V] {d : ℕ} {q : V → Fin d → ℝ} {g : V → Fin (d + 1) → ℝ} {θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)} {ρ : V → ℝ}
    (h : ∀ v, 0 < ρ v ∧ g v = ρ v • θ ((1 : ℝ), q v)) (GA : V → Fin (d + 1) → A) (hG : ∀ v, L.pv (GA v) = g v)
    (hs : ∀ D : Dual ℝ (Fin (d + 1) → ℝ), (∀ v, D (g v) = 0) → D = 0)
    (hx : ∀ φ : Dual ℝ (Fin (d + 1) → ℝ), φ ≠ 0 → (∀ v, 0 ≤ φ (g v)) → (∀ D : Dual ℝ (Fin (d + 1) → ℝ), (∀ v, φ (g v) = 0 → D (g v) = 0) → ∃ c : ℝ, D = c • φ) →
      ∃ w : Fin (d + 1) → A, (∀ x, φ x = L.pv w ⬝ᵥ x) ∧ ∀ v, φ (g v) = 0 → w ⬝ᵥ GA v = 0) :
    AReal L q fun v => (Pm θ).map (algebraMap ℝ A) *ᵥ GA v := by
  have hQ : ∀ v, Qm θ *ᵥ hz (q v) = (ρ v)⁻¹ • g v := fun v => by
    rw [Qm, LinearMap.toMatrix'_mulVec, (h v).2, smul_smul, inv_mul_cancel₀ (h v).1.ne', one_smul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    congr 1
  refine ⟨fun v => ⟨ρ v, (h v).1, ?_⟩, fun Z hZ => ?_⟩
  · rw [pv_mulVec, hG, Pm, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, (h v).2]
    simp only [LinearEquiv.coe_coe, map_smul, LinearEquiv.symm_apply_apply]
    rfl
  obtain ⟨φ, h1, h2⟩ := (face_vec h Z).1 hZ.1
  have key := cone_ind g hs (fun Z => PU6.IsFace q Z ∧ (PT4.Nil.IsFacet q Z → ∃ (φ : Dual ℝ (Fin (d + 1) → ℝ)) (w : Fin (d + 1) → A), (∀ x, φ x = L.pv w ⬝ᵥ x) ∧ (∀ v, 0 ≤ φ (g v)) ∧
      (∀ v, φ (g v) = 0 ↔ v ∈ Z) ∧ ∀ v ∈ Z, w ⬝ᵥ GA v = 0))
    ⟨(face_vec h _).2 ⟨0, fun v => le_rfl, fun v => by simp⟩, fun k => absurd rfl k.2.1⟩
    (by
      rintro Z Z' ⟨a, a'⟩ ⟨b, b'⟩
      obtain ⟨α, a1, a2⟩ := (face_vec h Z).1 a
      obtain ⟨β, b1, b2⟩ := (face_vec h Z').1 b
      refine ⟨(face_vec h _).2 ⟨α + β, fun v => add_nonneg (a1 v) (b1 v), fun v => ?_⟩, fun k => ?_⟩
      · rw [LinearMap.add_apply, add_eq_zero_iff_of_nonneg (a1 v) (b1 v), a2, b2]; rfl
      · rcases k.2.2 Z a Set.inter_subset_left with e | e
        · rw [← e] at k ⊢; exact a' k
        · rcases k.2.2 Z' b Set.inter_subset_right with e' | e'
          · rw [← e'] at k ⊢; exact b' k
          · exact absurd (by rw [e, e', Set.univ_inter]) k.2.1)
    (fun φ h0 hn hr => ⟨(face_vec h _).2 ⟨φ, hn, fun v => Iff.rfl⟩, fun _ => by
      obtain ⟨w, k1, k2⟩ := hx φ h0 hn hr
      exact ⟨φ, w, k1, hn, fun v => Iff.rfl, k2⟩⟩) φ h1
  have eZ : {v | φ (g v) = 0} = Z := Set.ext h2
  rw [eZ] at key
  obtain ⟨φ, w, k0, k1, k2, k3⟩ := key.2 hZ
  have val : ∀ v, L.pv (w ᵥ* (Qm θ).map (algebraMap ℝ A)) ⬝ᵥ hz (q v) = (ρ v)⁻¹ * φ (g v) := fun v => by
    rw [pv_vecMul, ← Matrix.dotProduct_mulVec, hQ, dotProduct_smul, k0, smul_eq_mul]
  refine ⟨w ᵥ* (Qm θ).map (algebraMap ℝ A), fun v => ?_, fun v => ?_, fun v hv => ?_⟩
  · rw [val]; exact mul_nonneg (inv_nonneg.2 (h v).1.le) (k1 v)
  · rw [val, mul_eq_zero, or_iff_right (inv_ne_zero (h v).1.ne'), k2]
  · rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.map_mul, QP, Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]
    exact k3 v hv

end

end PT4.LocSch
