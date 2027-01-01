/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Planes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
FROM AN A-REALIZATION OF THE POLYTOPE OF THE ENGINE TO A LIFTED TABLE. Each valid cell of a weak system is a facet of its polytope; so an A-realization X0 gives, after the real chart and real positive factors, vectors in A^5 whose residues are exactly the real vectors, and forms over A of all valid cells whose residues are exactly the forms T(pt x, pt r).
HAND PROOF. (1) `side_np`, `side_nd`: two sides of the parabola polygon that are not the closing side have different directions (the sums of neighbours increase); two neighbouring sides, the closing one included, have different directions.
(2) `cell_form`: a real form that kills the sides t-1, t and the rows r-1, r is d T(pt x_t, pt r), d its value at e0: two linear equations with a determinant that is not 0 for each pair of coordinates.
(3) `cell_facet`: the zero set of T(cell) is a face; it is not everything; a face that contains it is the zero set of a form ≥ 0 that is d T(cell) by (2): d = 0 gives everything, d ≠ 0 the same set.
(4) `liftS`: X0 v has residue σ (1, q v), σ > 0; put W v = (ρ/σ) Q X0 v (Q the inverse of the chart matrix P). Its residue is gvec v. The form α of the facet of the cell gives α P, which kills the W v on the facet, and its residue is d T(cell) with d > 0 by (2); divide by d.
FIDELITY. `vec`, `ok`, `rim`, `Inc`, `pol` are those of `Library/NumberFields/Defs.lean`; `SideA` is that of `Library/LocalStructure/Planes.lean`. Only the forms of the valid cells are used; the other facets of an A-realization are not needed.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
In a polytope of the engine the zero set of each valid cell is a facet (`cell_facet`). So each A-realization gives, after a real change of coordinates and real positive factors, vectors over A with exactly the real residues and forms over A for all valid cells with exactly the real residues (`liftS`).
-/

/-! # Local structure: incidences

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.LocSch

export PT4.Arith (Inc)

end PT4.LocSch

open scoped Matrix
open Module PT4.Red PT4.Arith PT4.Cls PT4.Nil
namespace PT4.LocSch

section sides

variable {n : ℕ} {f : ℕ → ℝ}
theorem side_np [NeZero n] (hf : Inc1 n f) (hn : 3 ≤ n) (i k : ZMod n) (hi : i ≠ ((n - 1 : ℕ) : ZMod n)) (hk : k ≠ ((n - 1 : ℕ) : ZMod n)) (hik : i ≠ k) :
    side n f i.val 1 * side n f k.val 2 - side n f i.val 2 * side n f k.val 1 ≠ 0 := by
  have lt : ∀ j : ZMod n, j ≠ ((n - 1 : ℕ) : ZMod n) → j.val + 1 < n := by
    intro j hj
    have := ZMod.val_lt j
    by_contra c
    apply hj
    rw [show n - 1 = j.val by omega, ZMod.natCast_zmod_val]
  have li := lt i hi
  have lk := lt k hk
  have mono : ∀ a b : ℕ, a < b → b + 1 < n → f a + f (a + 1) < f b + f (b + 1) := fun a b h h' => add_lt_add (hf a b h (by omega)) (hf (a + 1) (b + 1) (by omega) h')
  simp only [side, li, lk, ite_true, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero]
  rcases lt_trichotomy i.val k.val with h | h | h
  · have := mono _ _ h lk
    intro e; linarith
  · exact absurd (ZMod.val_injective _ h) hik
  · have := mono _ _ h li
    intro e; linarith

theorem side_nd [NeZero n] (hf : Inc1 n f) (hn : 3 ≤ n) (t : ZMod n) :
    side n f (t - 1).val 1 * side n f t.val 2 - side n f (t - 1).val 2 * side n f t.val 1 ≠ 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by ring⟩
  rw [add_sub_cancel_right, puValSucc (by omega) s]
  have hs := ZMod.val_lt s
  generalize s.val = u at hs
  by_cases h1 : u + 1 < n
  · rw [ite_eq_left h1]
    by_cases h2 : u + 1 + 1 < n
    · simp only [side, h1, h2, ite_true, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero]
      have := hf u (u + 1 + 1) (by omega) h2
      intro e; linarith
    · simp only [side, h1, h2, ite_true, ite_false, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero]
      have := hf 0 u (by omega) (by omega)
      intro e; linarith
  · rw [ite_eq_right h1]
    have h2 : 0 + 1 < n := by omega
    simp only [side, h1, h2, ite_true, ite_false, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero, zero_add]
    have := hf 1 u (by omega) (by omega)
    intro e; linarith

theorem side_two (t : ℕ) : side n f t 2 ≠ 0 := by unfold side; split_ifs <;> simp

end sides

section

variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}
theorem inc_col (hA : Sys0 N1 M1 X C) : Inc1 (nn N1 X) (col N1 X) := fun a b h h' => (layout0 hA).mono a b h h'

theorem inc_row : Inc1 (mm M1) (fun k => (k : ℝ)) := fun a b h _ => (Nat.cast_lt (α := ℝ)).2 h

/-- the real table of the model -/
theorem side_real (hA : Sys0 N1 M1 X C) : Side (fun t => vec N1 M1 X C (.inl t)) (fun r => vec N1 M1 X C (.inr (.inl r))) (fun c => vec N1 M1 X C (.inr (.inr c)))
    (fun t r => TL (pt (col N1 X t.val)) (pt (r.val : ℝ))) (ok N1 M1 X C) (rim N1 M1 X C) where
  fv := fun _ _ o i => form_val hA o (.inl i)
  fu := fun _ _ o j => form_val hA o (.inr (.inl j))
  fw := fun _ _ o c => form_val hA o (.inr (.inr c))
  off := (layout0 hA).off
  row := (layout0 hA).row
  dom := (layout0 hA).dom

theorem side_real' (hA : Sys0 N1 M1 X C) : Side (fun r => vec N1 M1 X C (.inr (.inl r))) (fun t => vec N1 M1 X C (.inl t)) (fun c => vec N1 M1 X C (.inr (.inr c)))
    (fun r t => TL (pt (col N1 X t.val)) (pt (r.val : ℝ))) (fun r t => ok N1 M1 X C t r) (fun c r t => rim N1 M1 X C c t r) where
  fv := fun _ _ o j => form_val hA o (.inr (.inl j))
  fu := fun _ _ o i => form_val hA o (.inl i)
  fw := fun _ _ o c => form_val hA o (.inr (.inr c))
  off := fun c => by obtain ⟨t, r, o, k⟩ := (layout0 hA).off c; exact ⟨r, t, o, k⟩
  row := (layout0 hA).colu
  dom := (layout0 hA).dom'

/-- a real form that kills the four polygon vertices of a valid cell is a multiple of the form of the cell -/
theorem cell_form (hA : Sys0 N1 M1 X C) {t : ZMod (nn N1 X)} {r : ZMod (mm M1)} (o : ok N1 M1 X C t r) (D : Fin 5 → ℝ) (h : ∀ v, Inc N1 M1 X C t r v → D ⬝ᵥ vec N1 M1 X C v = 0) (x : Fin 5 → ℝ) :
    D ⬝ᵥ x = D 0 * T (pt (col N1 X t.val)) (pt (r.val : ℝ)) x := by
  have hn : 3 ≤ nn N1 X := by simp only [nn]; omega
  have hm : 3 ≤ mm M1 := by simp only [mm]; omega
  have hT : ∀ v, Inc N1 M1 X C t r v → T (pt (col N1 X t.val)) (pt (r.val : ℝ)) (vec N1 M1 X C v) = 0 := fun v hv => (form_val hA o v).2.2 hv
  have key : ∀ v, Inc N1 M1 X C t r v → (D 1 - D 0 * col N1 X t.val) * vec N1 M1 X C v 1 + (D 2 - D 0 * col N1 X t.val ^ 2) * vec N1 M1 X C v 2 + (D 3 - D 0 * (r.val : ℝ)) * vec N1 M1 X C v 3 + (D 4 - D 0 * (r.val : ℝ) ^ 2) * vec N1 M1 X C v 4 = 0 := by
    intro v hv
    have a := h v hv
    have b := hT v hv
    simp only [dotProduct, Fin.sum_univ_five] at a
    simp only [T, pt] at b
    linear_combination a - D 0 * b
  have a1 := key (.inl (t - 1)) (Or.inr (by ring))
  have a2 := key (.inl t) (Or.inl rfl)
  have b1 := key (.inr (.inl (r - 1))) (Or.inr (by ring))
  have b2 := key (.inr (.inl r)) (Or.inl rfl)
  have dA := side_nd (inc_col hA) hn t
  have dB := side_nd (inc_row (M1 := M1)) hm r
  simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, zero_add] at a1 a2 b1 b2
  have e1 : D 1 - D 0 * col N1 X t.val = 0 := (mul_eq_zero.1 (show _ * _ = (0 : ℝ) by linear_combination side (nn N1 X) (col N1 X) t.val 2 * a1 - side (nn N1 X) (col N1 X) (t - 1).val 2 * a2)).resolve_right dA
  have e2 : D 2 - D 0 * col N1 X t.val ^ 2 = 0 := (mul_eq_zero.1 (show _ * _ = (0 : ℝ) by linear_combination -side (nn N1 X) (col N1 X) t.val 1 * a1 + side (nn N1 X) (col N1 X) (t - 1).val 1 * a2)).resolve_right dA
  have e3 : D 3 - D 0 * (r.val : ℝ) = 0 := (mul_eq_zero.1 (show _ * _ = (0 : ℝ) by linear_combination side (mm M1) (fun k => (k : ℝ)) r.val 2 * b1 - side (mm M1) (fun k => (k : ℝ)) (r - 1).val 2 * b2)).resolve_right dB
  have e4 : D 4 - D 0 * (r.val : ℝ) ^ 2 = 0 := (mul_eq_zero.1 (show _ * _ = (0 : ℝ) by linear_combination -side (mm M1) (fun k => (k : ℝ)) r.val 1 * b1 + side (mm M1) (fun k => (k : ℝ)) (r - 1).val 1 * b2)).resolve_right dB
  simp only [dotProduct, Fin.sum_univ_five, T, pt]
  linear_combination x 1 * e1 + x 2 * e2 + x 3 * e3 + x 4 * e4

/-- a real form as a vector -/
theorem dual_vec (φ : Dual ℝ (Fin 5 → ℝ)) (x : Fin 5 → ℝ) : φ x = (fun j => φ (Pi.single j 1)) ⬝ᵥ x := by
  rw [PT4.Arith.dual5 φ x]; simp only [dotProduct, Fin.sum_univ_five]; ring

/-- some vertex is not on a valid cell -/
theorem cell_out (hA : Sys0 N1 M1 X C) (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) : ∃ v, ¬ Inc N1 M1 X C t r v := by
  have hn : 4 ≤ nn N1 X := by simp only [nn]; omega
  refine ⟨.inl (t + 1), fun h => ?_⟩
  rcases h with h | h
  · exact nz1 hn (by linear_combination -h)
  · exact nz2 hn (by linear_combination -h)

/-- EACH VALID CELL IS A FACET -/
theorem cell_facet (hA : Sys0 N1 M1 X C) {t : ZMod (nn N1 X)} {r : ZMod (mm M1)} (o : ok N1 M1 X C t r) : IsFacet (Qc N1 M1 X.card X C rfl) {v | Inc N1 M1 X C t r v} := by
  refine ⟨(face_iff hA rfl _).2 ⟨TL (pt (col N1 X t.val)) (pt (r.val : ℝ)), fun v => ?_, ?_⟩, ?_, fun Z' hZ' sub => ?_⟩
  · rw [gv_vec]; exact (form_val hA o v).1
  · ext v; simp only [Set.mem_setOf_eq]; rw [gv_vec]; exact (form_val hA o v).2.symm
  · obtain ⟨v, hv⟩ := cell_out hA t r
    exact fun e => hv (Set.eq_univ_iff_forall.1 e v)
  · obtain ⟨φ, h1, h2⟩ := (face_iff hA rfl Z').1 hZ'
    have val : ∀ v : Vtx ι N1 M1 X, φ (vec N1 M1 X C v) = φ (Pi.single 0 1) * T (pt (col N1 X t.val)) (pt (r.val : ℝ)) (vec N1 M1 X C v) := by
      intro v
      rw [dual_vec φ]
      refine cell_form hA o _ (fun v hv => ?_) _
      have : v ∈ Z' := sub hv
      rw [h2] at this
      rw [← dual_vec, ← gv_vec]; exact this
    by_cases z : φ (Pi.single 0 1) = 0
    · right
      refine Set.eq_univ_iff_forall.2 fun v => ?_
      rw [h2]; show φ _ = 0
      rw [gv_vec, val, z, zero_mul]
    · left
      ext v
      rw [h2]; show φ _ = 0 ↔ Inc N1 M1 X C t r v
      rw [gv_vec, val, mul_eq_zero, or_iff_right z]
      exact (form_val hA o v).2

end

section

variable {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} {ι : Type} [Finite ι] {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}
theorem PQ {d : ℕ} (θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) : Pm θ * Qm θ = 1 := mul_eq_one_comm.1 (QP θ)

/-- the real chart: P gvec v is a positive multiple of (1, q v) -/
theorem chartP (hA : Sys0 N1 M1 X C) : ∃ ρ : Vtx ι N1 M1 X → ℝ, ∀ v, 0 < ρ v ∧ Pm (thC hA rfl) *ᵥ vec N1 M1 X C v = ρ v • hz (Qc N1 M1 X.card X C rfl v) ∧
    Qm (thC hA rfl) *ᵥ hz (Qc N1 M1 X.card X C rfl v) = (ρ v)⁻¹ • vec N1 M1 X C v := by
  obtain ⟨ρ, k⟩ := Classical.choose_spec (chart_c (ι := ι) hA rfl)
  have e : ∀ v, Pm (thC hA rfl) *ᵥ vec N1 M1 X C v = ρ v • hz (Qc N1 M1 X.card X C rfl v) := by
    intro v
    rw [← gv_vec, (k v).2, Pm, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
    simp only [LinearEquiv.coe_coe, map_smul]
    congr 1
    show consL 4 ((thC hA rfl).symm (thC hA rfl _)) = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  refine ⟨ρ, fun v => ⟨(k v).1, e v, ?_⟩⟩
  have := congrArg (fun x => Qm (thC hA rfl) *ᵥ x) (e v)
  simp only [Matrix.mulVec_mulVec, QP, Matrix.one_mulVec, Matrix.mulVec_smul] at this
  rw [this, smul_smul, inv_mul_cancel₀ (k v).1.ne', one_smul]

/-- THE LIFTED TABLE: W v is a positive real multiple of Q X0 v -/
theorem liftS (hA : Sys0 N1 M1 X C) (X0 : Vtx ι N1 M1 X → Fin 5 → A) (h : AReal L (Qc N1 M1 X.card X C rfl) X0) :
    ∃ (W : Vtx ι N1 M1 X → Fin 5 → A) (k : Vtx ι N1 M1 X → ℝ) (FA : ZMod (nn N1 X) → ZMod (mm M1) → Fin 5 → A),
      (∀ v, 0 < k v ∧ W v = algebraMap ℝ A (k v) • ((Qm (thC hA rfl)).map (algebraMap ℝ A) *ᵥ X0 v)) ∧ (∀ v, L.pv (W v) = vec N1 M1 X C v) ∧
      (∀ t r, ok N1 M1 X C t r → ∀ x, T (pt (col N1 X t.val)) (pt (r.val : ℝ)) x = L.pv (FA t r) ⬝ᵥ x) ∧ ∀ t r, ok N1 M1 X C t r → ∀ v, Inc N1 M1 X C t r v → FA t r ⬝ᵥ W v = 0 := by
  classical
  obtain ⟨ρ, hρ⟩ := chartP (ι := ι) hA
  choose σ hσ eσ using h.res
  let W : Vtx ι N1 M1 X → Fin 5 → A := fun v => algebraMap ℝ A (ρ v * (σ v)⁻¹) • ((Qm (thC hA rfl)).map (algebraMap ℝ A) *ᵥ X0 v)
  have W0 : ∀ v, L.pv (W v) = vec N1 M1 X C v := by
    intro v
    show L.pv (algebraMap ℝ A _ • _) = _
    rw [pv_smulR, pv_mulVec, eσ, Matrix.mulVec_smul, (hρ v).2.2, smul_smul, smul_smul]
    have a := (hρ v).1.ne'; have b := (hσ v).ne'
    rw [show ρ v * (σ v)⁻¹ * σ v * (ρ v)⁻¹ = 1 by field_simp, one_smul]
  have form : ∀ t r, ok N1 M1 X C t r → ∃ β : Fin 5 → A, (∀ x, T (pt (col N1 X t.val)) (pt (r.val : ℝ)) x = L.pv β ⬝ᵥ x) ∧ ∀ v, Inc N1 M1 X C t r v → β ⬝ᵥ W v = 0 := by
    intro t r o
    obtain ⟨α, h1, h2, h3⟩ := h.fac _ (cell_facet hA o)
    let β0 : Fin 5 → A := α ᵥ* (Pm (thC hA rfl)).map (algebraMap ℝ A)
    have b1 : ∀ v, L.pv β0 ⬝ᵥ vec N1 M1 X C v = ρ v * (L.pv α ⬝ᵥ hz (Qc N1 M1 X.card X C rfl v)) := by
      intro v
      rw [pv_vecMul, ← Matrix.dotProduct_mulVec, (hρ v).2.1, dotProduct_smul, smul_eq_mul]
    have z : ∀ v, L.pv β0 ⬝ᵥ vec N1 M1 X C v = 0 ↔ Inc N1 M1 X C t r v := fun v => by
      rw [b1, mul_eq_zero, or_iff_right (hρ v).1.ne']; exact h2 v
    have cf := cell_form hA o (L.pv β0) (fun v hv => (z v).2 hv)
    have d0 : 0 < L.pv β0 0 := by
      obtain ⟨v, hv⟩ := cell_out hA t r
      have p1 : 0 ≤ L.pv β0 ⬝ᵥ vec N1 M1 X C v := by rw [b1]; exact mul_nonneg (hρ v).1.le (h1 v)
      have p2 : L.pv β0 ⬝ᵥ vec N1 M1 X C v ≠ 0 := fun e => hv ((z v).1 e)
      have p3 : 0 ≤ T (pt (col N1 X t.val)) (pt (r.val : ℝ)) (vec N1 M1 X C v) := (form_val hA o v).1
      rw [cf] at p1 p2
      by_contra c
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) p3
      exact p2 (le_antisymm this p1)
    refine ⟨algebraMap ℝ A (L.pv β0 0)⁻¹ • β0, fun x => ?_, fun v hv => ?_⟩
    · rw [pv_smulR, smul_dotProduct, cf, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ d0.ne', one_mul]
    · show _ ⬝ᵥ (algebraMap ℝ A _ • _) = 0
      rw [smul_dotProduct, dotProduct_smul]
      have e : β0 ⬝ᵥ ((Qm (thC hA rfl)).map (algebraMap ℝ A) *ᵥ X0 v) = α ⬝ᵥ X0 v := by
        show (α ᵥ* _) ⬝ᵥ _ = _
        rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, PQ, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
      rw [e, h3 v hv, smul_zero, smul_zero]
  choose! FA h1 h2 using form
  exact ⟨W, fun v => ρ v * (σ v)⁻¹, FA, fun v => ⟨mul_pos (hρ v).1 (inv_pos.2 (hσ v)), rfl⟩, W0, h1, h2⟩

end

end PT4.LocSch
