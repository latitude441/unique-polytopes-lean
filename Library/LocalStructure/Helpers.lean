/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.AllDims.Base
public import Library.Caps.Planes
public import Library.Classes.Code
public import Library.Classes.Cone
public import Library.Classes.Exist
public import Library.Classes.Fam
public import Library.Classes.Grid
public import Library.Classes.Host
public import Library.Classes.Lattice
public import Library.Classes.Main
public import Library.Classes.Model
public import Library.Classes.Planar
public import Library.Classes.Sys
public import Library.Classes.Uniqueness
public import Library.DimSix.Main
public import Library.FinitelyManyFacets.Main
public import Library.FlagCounterexample.FacA
public import Library.FlagCounterexample.Layout
public import Library.FlagInequality.Main
public import Library.Mirror.FinFold
public import Library.NumberFields.Columns
public import Library.NumberFields.Defs
public import Library.NumberFields.Down
public import Library.NumberFields.Exist
public import Library.NumberFields.IntegerPoints
public import Library.NumberFields.Layout
public import Library.NumberFields.ProjectiveUniqueness
public import Library.NumberFields.Reduct
public import Library.NumberFields.Separation
public import Library.NumberFields.Signs
public import Library.NumberFields.Unique
public import Library.OneField.Main
public import Library.Restrict.Core
public import Library.Restrict.Lin
public import Library.Restrict.Main
public import Library.Restrict.Slack
public import Library.Restriction.Defs
public import Library.ThreeFin.Count
public import Library.ThreeFin.Main
public import Library.ThreeFin.Stab
public import Library.Universal.Bridge
public import Library.Universal.Caps
public import Library.Universal.Col
public import Library.Universal.Down
public import Library.Universal.Eng
public import Library.Universal.Lay
public import Library.Universal.Main
public import Library.Universal.Map
public import Library.Universal.Plan
public import Library.Universal.Top

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Each declaration is a step of one of the modules of this folder: linear algebra over ℝ and over a local ring, coordinates and faces of polytopes, the layout of the caps, bounds for small numbers. The hand proofs of these modules use them; see their headings. The proofs here are short computations and linear algebra.

=== STATEMENTS
The Lean statements decide. A comment before a declaration gives its words. The file holds only the declarations that the modules of this folder use.
-/

/-! # Local structure: helpers

An extract: this file holds only the declarations that the theorems of this repository use. -/

section

open Module
namespace PT4.Nil

export PT4Fin (IsFacet)

/-! ## 1. Forms on ℝ × ℝ^d -/

/-- the form (x0, x) ↦ b x0 + a·x -/
noncomputable def frm {d : ℕ} (b : ℝ) (a : Fin d → ℝ) : Dual ℝ (ℝ × (Fin d → ℝ)) :=
  b • LinearMap.fst ℝ ℝ (Fin d → ℝ) + ∑ k, a k • (LinearMap.proj k ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ))

theorem frm_apply {d : ℕ} (b : ℝ) (a : Fin d → ℝ) (x : ℝ) (y : Fin d → ℝ) : frm b a (x, y) = b * x + ∑ k, a k * y k := by
  simp [frm, LinearMap.sum_apply]

theorem frm_one {d : ℕ} (b : ℝ) (a : Fin d → ℝ) (y : Fin d → ℝ) : frm b a (1, y) = b + ∑ k, a k * y k := by rw [frm_apply, mul_one]

/-- each form is of this kind -/
theorem frm_ex {d : ℕ} (φ : Dual ℝ (ℝ × (Fin d → ℝ))) : ∃ b a, φ = frm b a := by
  refine ⟨φ (1, 0), fun k => φ (0, Pi.single k 1), LinearMap.ext fun ⟨x, y⟩ => ?_⟩
  have e : ((x, y) : ℝ × (Fin d → ℝ)) = x • ((1 : ℝ), (0 : Fin d → ℝ)) + ∑ k, y k • ((0 : ℝ), (Pi.single k 1 : Fin d → ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · ext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [frm_apply, e, map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [mul_comm x]; congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end PT4.Nil

end

section

open Module PT4.Red PT4.Arith
namespace PT4.Cls

section

variable {ι : Type} {N1 M1 c : ℕ} {X X' : Finset ℝ} {C C' : ι → Ell}
/-- TWO EQUIVALENT MODELS HAVE THE SAME COLUMNS -/
theorem columns_eq (hA : Sys0 N1 M1 X C) (hA' : Sys0 N1 M1 X' C') (h : X.card = c) (h' : X'.card = c) (hx : ∀ t : ℕ, t ≤ 4 → col N1 X t = t) (hx' : ∀ t : ℕ, t ≤ 4 → col N1 X' t = t)
    (hq : PU6.IsProjIso (Qc N1 M1 c X C h) (Qc N1 M1 c X' C' h') (Equiv.refl _)) : ∀ t, t < N1 + c + 100 + 1 → col N1 X t = col N1 X' t := by
  obtain ⟨θ, ρ, k1⟩ := chart_c hA h
  obtain ⟨θ', ρ', k2⟩ := chart_c hA' h'
  obtain ⟨g, k, hg⟩ := hq
  refine col_core (n := N1 + c + 100 + 1) (m := mm M1) (by omega) (by simp only [mm]; omega) hx hx' (E := EE N1 M1 c X C) (E' := EE N1 M1 c X' C')
    (θ'.toLinearMap ∘ₗ g.toLinearMap ∘ₗ θ.symm.toLinearMap) (fun v => ρ v * k v / ρ' v) (fun v => div_pos (mul_pos (k1 v).1 (hg v).1) (k2 v).1) (fun v => ?_)
  have a := (k1 v).2
  have b := (k2 v).2
  have p := (k2 v).1.ne'
  show (θ'.toLinearMap ∘ₗ g.toLinearMap ∘ₗ θ.symm.toLinearMap) (gv N1 M1 c X C v) = (ρ v * k v / ρ' v) • gv N1 M1 c X' C' v
  rw [a, map_smul]
  show ρ v • θ' (g (θ.symm (θ ((1 : ℝ), Qc N1 M1 c X C h v)))) = _
  rw [θ.symm_apply_apply, (hg v).2, map_smul, Equiv.refl_apply, b, smul_smul, smul_smul]
  congr 1
  field_simp

end

end PT4.Cls

end

section

open Module PT4.Red PT4.Arith
namespace PT4.Cls

/-- a projective equivalence with the names is symmetric and transitive as far as it is needed here -/
theorem proj_two {V κ : Type} {v v' : V → Fin 4 → ℝ} {w : κ → Fin 4 → ℝ} {σ : V ≃ κ} (h : PU6.IsProjIso v w σ) (h' : PU6.IsProjIso v' w σ) : PU6.IsProjIso v v' (Equiv.refl V) := by
  obtain ⟨g, k, hk⟩ := h
  obtain ⟨g', k', hk'⟩ := h'
  refine ⟨g.trans g'.symm, fun i => k i / k' i, fun i => ⟨div_pos (hk i).1 (hk' i).1, ?_⟩⟩
  have p := (hk' i).1.ne'
  show g'.symm (g ((1 : ℝ), v i)) = (k i / k' i) • ((1 : ℝ), v' i)
  rw [(hk i).2, map_smul, div_eq_mul_inv, mul_smul]
  congr 1
  rw [LinearEquiv.symm_apply_eq, map_smul, (hk' i).2, smul_smul, inv_mul_cancel₀ p, one_smul]

end PT4.Cls

end

section

open Module PT4.Red PT4.Arith
namespace PT4.Cls

theorem Qc_in {ι : Type} [Finite ι] {N1 M1 c : ℕ} {X : Finset ℝ} {C : ι → Ell} (hA : Sys0 N1 M1 X C) (h : X.card = c) (L : Subfield ℝ) (hL : ∀ x ∈ X, x ∈ L) :
    ∀ v l, Qc N1 M1 c X C h v l ∈ L := by
  subst h
  exact (exist hA).coord L hL

end PT4.Cls

end

section

open Module PT4.Red PT4.Arith
namespace PT4.Eng

/-- two column lists that agree have the same further columns -/
theorem X_eq_of_col {N1 : ℕ} {X X' : Finset ℝ} (hg : PT4.Arith.Good N1 X) (hg' : PT4.Arith.Good N1 X') (hc : X.card = X'.card)
    (h : ∀ t, t < nn N1 X → col N1 X t = col N1 X' t) : X = X' := by
  have one : ∀ {A B : Finset ℝ}, PT4.Arith.Good N1 A → PT4.Arith.Good N1 B → A.card = B.card → (∀ t, t < nn N1 A → col N1 A t = col N1 B t) → A ⊆ B := by
    intro A B hA hB hAB hcol x hx
    obtain ⟨t, ht, e⟩ := col_surj hA (x := x) (Or.inl hx)
    have ht' : t < nn N1 B := by simp only [nn] at ht ⊢; omega
    have m := col_mem hB ht'
    rw [← hcol t ht, e] at m
    rcases m with m | ⟨k, -, hk⟩
    · exact m
    · exact absurd (by rw [hk]; push_cast; rfl : x = ((k : ℤ) : ℝ)) ((hA x hx).2.2 k)
  exact Finset.Subset.antisymm (one hg hg' hc h) (one hg' hg hc.symm (fun t ht => (h t (by simp only [nn] at ht ⊢; omega)).symm))

section

variable {Y ι : Type} [Finite ι] {N1 M1 c : ℕ} {X : Y → Finset ℝ} {C : Y → ι → Ell}
/-- two points with projectively equivalent polytopes are equal -/
theorem Input.eq_of_proj (h : Input N1 M1 c X C) {y y' : Y}
    (q : PU6.IsProjIso (PT4.Cls.Qc N1 M1 c (X y) (C y) (h.card y)) (PT4.Cls.Qc N1 M1 c (X y') (C y') (h.card y')) (Equiv.refl _)) : y = y' := by
  have e := PT4.Cls.columns_eq (h.sys y) (h.sys y') (h.card y) (h.card y') (h.small y) (h.small y') q
  refine h.inj y y' (X_eq_of_col (h.sys y).hX (h.sys y').hX (by rw [h.card y, h.card y']) (fun t ht => e t ?_))
  simp only [nn, h.card y] at ht; exact ht

end

end PT4.Eng

end

section

namespace PT4.Nil

export PT4.Red (T)

end PT4.Nil

open Module PT4.Red PT4.Arith PT4.Cls
namespace PT4.Nil

section

variable {V E : Type} {d : ℕ} [AddCommGroup E] [Module ℝ E] {q : V → Fin d → ℝ} {g : V → E} {θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E} {ρ : V → ℝ}
/-- a face is the zero set of a form ≥ 0 on the vectors -/
theorem face_vec (h : ∀ v, 0 < ρ v ∧ g v = ρ v • θ ((1 : ℝ), q v)) (Z : Set V) : PU6.IsFace q Z ↔ ∃ φ : Dual ℝ E, (∀ v, 0 ≤ φ (g v)) ∧ ∀ v, φ (g v) = 0 ↔ v ∈ Z := by
  constructor
  · rintro ⟨b, a, h1, h2⟩
    have k : ∀ v, (frm b a ∘ₗ θ.symm.toLinearMap) (g v) = ρ v * (b + ∑ k, a k * q v k) := fun v => by
      rw [(h v).2, map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe, θ.symm_apply_apply, frm_one, smul_eq_mul]
    refine ⟨frm b a ∘ₗ θ.symm.toLinearMap, fun v => by rw [k]; exact mul_nonneg (h v).1.le (h1 v), fun v => ?_⟩
    rw [k, h2, mul_eq_zero, or_iff_right (h v).1.ne']; rfl
  · rintro ⟨φ, h1, h2⟩
    obtain ⟨b, a, e⟩ := frm_ex (φ ∘ₗ θ.toLinearMap)
    have k : ∀ v, φ (g v) = ρ v * (b + ∑ k, a k * q v k) := fun v => by
      rw [(h v).2, map_smul, ← frm_one, ← e, smul_eq_mul]; rfl
    refine ⟨b, a, fun v => ?_, ?_⟩
    · have := h1 v; rw [k] at this; exact (mul_nonneg_iff_of_pos_left (h v).1).1 this
    · ext v; rw [← h2, k, mul_eq_zero, or_iff_right (h v).1.ne']; rfl

end

section

variable {κ : Type} {n m : ℕ} {f g f' : ℕ → ℝ} {E : κ → Ell} {E' : κ → Fin 5 → ℝ}
theorem span_grid [NeZero n] [NeZero m] (G : Grid n m f g E) (D : Dual ℝ (Fin 5 → ℝ)) (hD : ∀ v, D (gvec n m f g E v) = 0) : D = 0 := by
  by_contra k
  obtain ⟨c, p, q, c0, e⟩ := norm_form G k fun v => (hD v).ge
  obtain ⟨c', p', q', c0', e'⟩ := norm_form G (φ := -D) (neg_ne_zero.2 k) fun v => by rw [LinearMap.neg_apply, hD v, neg_zero]
  have x := LinearMap.congr_fun e (Pi.single 0 1)
  have x' := LinearMap.congr_fun e' (Pi.single 0 1)
  rw [LinearMap.smul_apply, TL_apply] at x x'
  rw [LinearMap.neg_apply] at x'
  simp [T] at x x'
  linarith

end

end PT4.Nil

end

section

open MvPolynomial
namespace PT4.G

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

/-- a type of polytope has at least one class -/
theorem cls_nonempty {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) : Nonempty (Cls v) := ⟨cl (base hv)⟩

end PT4.G

end

section

open Module MvPolynomial
namespace PT4.GConv

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4.G (Reg Basic Real coord Cls cl Over FaceAs Restr Carries Homeo Biregular SameType RegFam Input G2Gen)
open PT4Fin (Eh hom)
variable {V : Type} [Finite V] {d r : ℕ} {v : V → Fin d → ℝ}
/-- THE CLASSES ARE THE MATRICES IN NORMAL FORM (the first half of the target): for every d-polytope v and every spanning forest T of the graph of the non-zero places. The class of w goes to
the only matrix in `NF v T` that is a slack matrix of w, and a class is over L exactly if its matrix is over L. -/
theorem classes_are_matrices (hv : IsPolytope v) {T : SimpleGraph (V ⊕ Fac v)} (hT : SpanForest T (graph v)) :
    ∃ Θ : Cls v ≃ NF v T, (∀ (w : Real v) (M : NF v T), Θ (cl w) = M ↔ IsSlack w.1 M.1) ∧ (∀ c L, Over c L ↔ ∀ n, (Θ c).1 n ∈ L) ∧ Homeo Θ ∧ Biregular Θ := by
  obtain ⟨z, hz⟩ := whole hv
  obtain ⟨Θ, h1, -, h3, h4, h5⟩ := classes hv hT hz
  exact ⟨Θ, h1, h3, h4, h5⟩

end PT4.GConv

open Module MvPolynomial
end

section

open Module PT4.Red PT4.Arith PT4.Cls
namespace PT4.Gf

section

variable {Q R : Type} {D : Dat Q R} {fr : ℤ → ℝ}
theorem planar (O : D.Ok) (V : D.Val fr) (a : ZMod (D.N1 + D.S.card + 100 + 1) → ℝ × ℝ) (pa : Poly a)
    (ha : ∀ t, ∀ k : ℕ, col D.N1 (XS D.S fr) t.val = k → a t = pt (k : ℝ))
    (hc : ∀ i : Q ⊕ R, ∃ f g : Fin 3 → ℝ, ∀ t r, okc D.N1 D.M1 D.S.card (XS D.S fr) (D.C fr) t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
      (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (D.C fr i).F (col D.N1 (XS D.S fr) t.val) (r.val : ℝ) = 0)) :
    ∃ A : ℤ → ℝ × ℝ, PC D A ∧ ∀ fr', Fr fr' → (∀ p ∈ D.S, A (2 * (p : ℤ) + 1) = pt (p + fr' p)) → ∀ t : ZMod (D.N1 + D.S.card + 100 + 1), a t = pt (col D.N1 (XS D.S fr') t.val) := by
  have hX : (XS D.S fr).card = D.S.card := card_XS V.f _
  have hlt := O.slt
  have hg := good_XS V.f hlt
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
  have ne : ∀ y y', Cd D.N1 D.S y → Cd D.N1 D.S y' → y ≠ y' → τ y ≠ τ y' := by
    intro y y' h h' q e
    apply q
    rw [← (hτ y h).1, ← (hτ y' h').1, e]
  have ev : ∀ m : ℕ, m ≤ D.N1 + 100 → a (τ (2 * m)) = pt m := by
    intro m hm
    refine ha _ m ?_
    rw [(hτ (2 * m) (Or.inl ⟨m, hm, rfl⟩)).2, vl_even]; simp
  have rval : ∀ z : ℕ, z < mm D.M1 → ((z : ℕ) : ZMod (mm D.M1)).val = z := fun z hz => ZMod.val_cast_of_lt hz
  have V0 : ∀ (i : Q ⊕ R) (f g : Fin 3 → ℝ), (∀ t r, okc D.N1 D.M1 D.S.card (XS D.S fr) (D.C fr) t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
      (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (D.C fr i).F (col D.N1 (XS D.S fr) t.val) (r.val : ℝ) = 0)) →
      ∀ y, Cd D.N1 D.S y → ∀ z : ℕ, z < mm D.M1 → D.Rm i y z → PT4.Arith.aff f (a (τ y)) + PT4.Arith.aff g (pt (z : ℝ)) = 0 := by
    intro i f g hfg y hy z hz hR
    have F0 : (D.C fr i).F (col D.N1 (XS D.S fr) (τ y).val) (((z : ℕ) : ZMod (mm D.M1)).val : ℝ) = 0 := by
      rw [rval z hz, (hτ y hy).2]; exact (co.zero i y hy z).2 hR
    have q := (hfg (τ y) (z : ZMod (mm D.M1)) (rim_okc S0 hX i _ _ F0)).2.2 F0
    rwa [rval z hz] at q
  have V1 : ∀ (i : Q ⊕ R) (f g : Fin 3 → ℝ), (∀ t r, okc D.N1 D.M1 D.S.card (XS D.S fr) (D.C fr) t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
      (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (D.C fr i).F (col D.N1 (XS D.S fr) t.val) (r.val : ℝ) = 0)) →
      ∀ z : ℕ, z < mm D.M1 → ∀ y1 y2 : ℤ, (∀ y, D.Rm i y z → y = y1 ∨ y = y2) → ∃ t, PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (z : ℝ)) ≠ 0 := by
    intro i f g hfg z hz y1 y2 hy
    obtain ⟨t, o, n1, n2⟩ := row_c S0 hX (z : ZMod (mm D.M1)) (τ y1) (τ y2)
    refine ⟨t, fun e => ?_⟩
    have F0 := (hfg t _ o).2.1 (by rw [rval z hz]; exact e)
    rw [rval z hz, (cc t).1] at F0
    have R := (co.zero i _ (cc t).2 z).1 F0
    rcases hy _ R with q | q
    · exact n1 (inj t y1 (q ▸ (cc t).2) q)
    · exact n2 (inj t y2 (q ▸ (cc t).2) q)
  refine ⟨fun y => a (τ y), ⟨ev, ?_, ?_, ?_⟩, ?_⟩
  · -- chord caps
    intro q
    obtain ⟨f, g, hfg⟩ := hc (.inl q)
    have l := O.low (.inl q)
    obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = D.T (.inl q) := ⟨(D.T (.inl q)).toNat, by unfold Dat.T; omega⟩
    have hT' : T + 1 < mm D.M1 := by unfold Dat.T at hT; simp only [mm, Dat.M1]; omega
    have o := O.ord q
    have R0 : ∀ y : ℤ, (D.Rm (.inl q) y (T : ℕ) ↔ y = D.o1 q ∨ y = D.o2 q) := by
      intro y; show CR _ _ _ _ _ _ _ ↔ _; unfold CR; omega
    have R1 : ∀ y : ℤ, (D.Rm (.inl q) y (T + 1 : ℕ) ↔ y = D.o3 q ∨ y = D.o4 q) := by
      intro y; show CR _ _ _ _ _ _ _ ↔ _; unfold CR; push_cast; omega
    obtain ⟨c1, c2, c3, c4⟩ := O.cd q
    obtain ⟨t0, h0⟩ := V1 (.inl q) f g hfg T (by omega) _ _ (fun y h => (R0 y).1 h)
    exact cross (V0 _ f g hfg _ c1.cd T (by omega) ((R0 _).2 (Or.inl rfl))) (V0 _ f g hfg _ c2.cd T (by omega) ((R0 _).2 (Or.inr rfl)))
      (V0 _ f g hfg _ c3.cd (T + 1) hT' ((R1 _).2 (Or.inl rfl))) (V0 _ f g hfg _ c4.cd (T + 1) hT' ((R1 _).2 (Or.inr rfl))) h0
  · -- square caps
    intro r u m w hu hm hw hq
    obtain ⟨f, g, hfg⟩ := hc (.inr r)
    have l := O.low (.inr r)
    have e3 := O.e3 r
    obtain ⟨c0, c1, c2, c3⟩ := Dat.cbe O r
    obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = D.T (.inr r) := ⟨(D.T (.inr r)).toNat, by unfold Dat.T; omega⟩
    have hT' : 5 ≤ T ∧ T + 7 < mm D.M1 := by unfold Dat.T at hT; simp only [mm, Dat.M1]; omega
    have h5 : ((T - 5 : ℕ) : ℝ) = (T : ℝ) - 5 := by rw [Nat.cast_sub hT'.1]; norm_num
    have hE : a (τ (2 * D.e r)) = pt (D.e r) := by
      obtain ⟨n, hn⟩ : ∃ n : ℕ, D.e r = n := ⟨(D.e r).toNat, by omega⟩
      rw [hn, ev n (by omega)]; simp
    have Rs : ∀ y z : ℤ, D.Rm (.inr r) y z ↔ QR (y - 2 * D.e r) (z - D.T (.inr r)) := fun y z => Iff.rfl
    have r1 := V0 _ f g hfg _ c0.cd (T + 5) (by omega) ((Rs _ _).2 (by unfold QR; omega))
    have r2 := V0 _ f g hfg _ c0.cd (T - 5) (by omega) ((Rs _ _).2 (by unfold QR; omega))
    have r3 := V0 _ f g hfg _ c3.cd (T + 5) (by omega) ((Rs _ _).2 (by unfold QR; omega))
    have r4 := V0 _ f g hfg _ c1.cd (T + 7) (by omega) ((Rs _ _).2 (by unfold QR; omega))
    have r5 := V0 _ f g hfg _ c2.cd (T + 1) (by omega) ((Rs _ _).2 (by unfold QR; omega))
    obtain ⟨t0, h0⟩ := V1 _ f g hfg (T + 7) (by omega) (2 * D.e r + 5) (2 * D.e r + 5) (fun y h => by have := (Rs _ _).1 h; unfold QR at this; omega)
    rw [hE] at r1 r2
    rw [hw] at r3; rw [hu] at r4; rw [hm] at r5
    rw [h5] at r2
    push_cast at r1 r3 r4 r5 h0
    exact sq_alg hq r1 r2 r3 r4 r5 h0
  · -- the order
    intro p hp hp1
    have pl := hlt p hp
    have c0 : Cd D.N1 D.S (2 * (p : ℤ)) := Or.inl ⟨p, by omega, rfl⟩
    have c1 : Cd D.N1 D.S (2 * (p : ℤ) + 1) := Or.inr ⟨p, hp, rfl⟩
    have c2 : Cd D.N1 D.S (2 * (p : ℤ) + 2) := Or.inl ⟨p + 1, by omega, by push_cast; ring⟩
    have c3 : Cd D.N1 D.S (2 * (p : ℤ) - 2) := Or.inl ⟨p - 1, by omega, by omega⟩
    have c4 : Cd D.N1 D.S (2 * (p : ℤ) + 4) := Or.inl ⟨p + 2, by omega, by push_cast; ring⟩
    have back : ∀ y y', Cd D.N1 D.S y → Cd D.N1 D.S y' → y < y' → (τ y).val < (τ y').val := by
      intro y y' h h' q
      by_contra k
      rcases Nat.lt_or_eq_of_le (not_lt.1 k) with k | k
      · have := mono _ _ k; rw [(hτ y h).1, (hτ y' h').1] at this; omega
      · exact ne y' y h' h (by omega) (ZMod.val_injective _ k)
    have sc : ∀ y, Cd D.N1 D.S y → Cd D.N1 D.S (y + 1) → τ (y + 1) = τ y + 1 := by
      intro y h h'
      have b1 := back _ _ h h' (by omega)
      have b3 := ZMod.val_lt (τ (y + 1))
      have vs : (τ y + 1).val = (τ y).val + 1 := by rw [puValSucc (by omega), ite_eq_left (by omega)]
      apply ZMod.val_injective
      rw [vs]
      by_contra k
      have k' : (τ y + 1).val < (τ (y + 1)).val := by omega
      have m1 := mono _ _ k'
      have m0 := mono (τ y) (τ y + 1) (by omega)
      rw [(hτ _ h').1] at m1
      rw [(hτ _ h).1] at m0
      omega
    have s1 := sc _ c0 c1
    have s2 := sc _ c1 (by rw [show 2 * (p : ℤ) + 1 + 1 = 2 * (p : ℤ) + 2 by ring]; exact c2)
    rw [show 2 * (p : ℤ) + 1 + 1 = 2 * (p : ℤ) + 2 by ring] at s2
    constructor
    · obtain ⟨u, v, w, h⟩ := pa (τ (2 * (p : ℤ)))
      refine ⟨u, v, w, (h _).2.2 (Or.inl rfl), (h _).2.2 (Or.inr s1), ?_, ?_⟩
      · refine lt_of_le_of_ne (h _).1 (fun q => ?_)
        rcases (h _).2.1 q.symm with q | q
        · exact ne _ _ c3 c0 (by omega) q
        · exact ne _ _ c3 c1 (by omega) (q.trans s1.symm)
      · refine lt_of_le_of_ne (h _).1 (fun q => ?_)
        rcases (h _).2.1 q.symm with q | q
        · exact ne _ _ c2 c0 (by omega) q
        · exact ne _ _ c2 c1 (by omega) (q.trans s1.symm)
    · obtain ⟨u, v, w, h⟩ := pa (τ (2 * (p : ℤ) + 1))
      refine ⟨u, v, w, (h _).2.2 (Or.inl rfl), (h _).2.2 (Or.inr s2), ?_, ?_⟩
      · refine lt_of_le_of_ne (h _).1 (fun q => ?_)
        rcases (h _).2.1 q.symm with q | q
        · exact ne _ _ c0 c1 (by omega) q
        · exact ne _ _ c0 c2 (by omega) (q.trans s2.symm)
      · refine lt_of_le_of_ne (h _).1 (fun q => ?_)
        rcases (h _).2.1 q.symm with q | q
        · exact ne _ _ c4 c1 (by omega) q
        · exact ne _ _ c4 c2 (by omega) (q.trans s2.symm)
  · intro fr' hf' sol t
    have e := cd_eq V.f hf' hlt (t := t.val) (ZMod.val_lt t)
    have cc' := (col_code hf' hlt (t := t.val) (by simp only [nn, card_XS hf']; exact ZMod.val_lt t)).1
    have tt := inj t _ (cc t).2 rfl
    rw [cc', ← e]
    rcases (cc t).2 with ⟨m, h1, h2⟩ | ⟨p, hp, h2⟩
    · rw [h2] at tt ⊢; rw [tt, vl_even, ev m h1]; simp
    · rw [h2] at tt ⊢; rw [tt, vl_odd]; simpa using sol p hp

end

end PT4.Gf

end

section

open Module PT4.Red PT4.Arith
namespace PT4.Eng

section

variable {Y ι : Type} {N1 M1 : ℕ} {SS : Finset ℕ} {fr : Y → ℤ → ℝ} {C : Y → ι → Ell} {Hh Rr : ι → ℤ → ℤ → Prop}
/-- equal column sets give equal numbers at the places -/
theorem fr_eq_of_XS {f f' : ℤ → ℝ} (hf : PT4.Cls.Fr f) (hf' : PT4.Cls.Fr f') (e : PT4.Cls.XS SS f = PT4.Cls.XS SS f') :
    ∀ p ∈ SS, f p = f' p := by
  intro p hp
  have h1 : PT4.Cls.vl f (2 * (p : ℤ) + 1) ∈ PT4.Cls.XS SS f := PT4.Cls.mem_XS.2 ⟨p, hp, rfl⟩
  rw [e] at h1
  obtain ⟨p', -, hp'⟩ := PT4.Cls.mem_XS.1 h1
  have c1 := PT4.Cls.xi_vl hf (2 * (p : ℤ) + 1)
  have c2 := PT4.Cls.xi_vl hf' (2 * (p' : ℤ) + 1)
  rw [← hp', c1] at c2
  have pp : (p' : ℤ) = p := by omega
  rw [pp, PT4.Cls.vl_odd, PT4.Cls.vl_odd] at hp'
  linarith

/-- THE CODE DATA ARE AN INPUT OF THE ENGINE -/
theorem input_code (hS : ∀ p ∈ SS, 4 ≤ p ∧ p < N1) (hO : ∀ p ∈ SS, p % 12 = 3 ∨ p % 12 = 7) (hfr : ∀ y, PT4.Cls.Fr (fr y))
    (sys : ∀ y, PT4.Cls.Sys0 N1 M1 (PT4.Cls.XS SS (fr y)) (C y)) (code : ∀ y, PT4.Cls.Code N1 SS (fr y) (C y) Hh Rr) (far : PT4.Cls.Far N1 M1 Hh)
    (inj : ∀ y y', (∀ p ∈ SS, fr y p = fr y' p) → y = y')
    (rigid : ∀ (y : Y) (a : ZMod (N1 + SS.card + 100 + 1) → ℝ × ℝ), PT4.Red.Poly a →
      (∀ t, ∀ k : ℕ, col N1 (PT4.Cls.XS SS (fr y)) t.val = k → a t = PT4.Arith.pt (k : ℝ)) →
      (∀ i : ι, ∃ f g : Fin 3 → ℝ, ∀ t r, PT4.Cls.okc N1 M1 SS.card (PT4.Cls.XS SS (fr y)) (C y) t r →
        0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (PT4.Arith.pt (r.val : ℝ)) ∧
        (PT4.Arith.aff f (a t) + PT4.Arith.aff g (PT4.Arith.pt (r.val : ℝ)) = 0 ↔ (C y i).F (col N1 (PT4.Cls.XS SS (fr y)) t.val) (r.val : ℝ) = 0)) →
      ∃ y', ∀ t, a t = PT4.Arith.pt (col N1 (PT4.Cls.XS SS (fr y')) t.val)) :
    Input N1 M1 SS.card (fun y => PT4.Cls.XS SS (fr y)) C where
  sys := sys
  card := fun y => PT4.Cls.card_XS (hfr y) SS
  grid := fun y => PT4.Cls.grid_of (hfr y) (fun p hp => (hS p hp).2) hO (sys y) (code y) far (PT4.Cls.card_XS (hfr y) SS)
  same := fun y y' => PT4.Cls.same_of (hfr y) (hfr y') (fun p hp => (hS p hp).2) (code y) (code y') (PT4.Cls.card_XS (hfr y) SS) (PT4.Cls.card_XS (hfr y') SS)
  big := by
    intro y x hx
    obtain ⟨p, hp, rfl⟩ := PT4.Cls.mem_XS.1 hx
    rw [PT4.Cls.vl_odd]
    have f := (hfr y (p : ℤ)).1
    have h4 : (4 : ℝ) ≤ ((p : ℤ) : ℝ) := by exact_mod_cast (hS p hp).1
    linarith
  inj := fun y y' e => inj y y' (fr_eq_of_XS (hfr y) (hfr y') e)
  rigid := rigid

end

end PT4.Eng

end

section

open Module PT4.Red PT4.Arith PT4.Cls
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PT4.Gf

section

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] (E : ES I K R) (N : ℕ)
/-! ## 4. The input of the engine -/

/-- THE LAYOUT IS AN INPUT OF THE ENGINE, for each family Y of points that lists all solutions of the system -/
theorem lay_input (h : E.Ok) {Y : Type} (val : Y → I → ℝ) (hv : ∀ y, E.Sl (val y)) (hn : ∀ y, E.Nr (val y)) (inj : Function.Injective val) (all : ∀ v, E.Sl v → ∃ y, val y = v) :
    PT4.Eng.Input (lay E N).N1 (lay E N).M1 (lay E N).S.card (fun y => XS (lay E N).S (fv E (val y))) (fun y => (lay E N).C (fv E (val y))) := by
  have O := lay_ok E N h
  have V := fun y => lay_val E N h (hv y) (hn y)
  refine PT4.Eng.input_code (Hh := (lay E N).H) (Rr := (lay E N).Rm) (fun p hp => ?_) O.sod (fun y => fv_fr E (hv y).bd) (fun y => Dat.sys O (V y)) (fun y => Dat.code O (V y)) (Dat.far O) (fun y y' q => ?_) (fun y a pa ha hc => ?_)
  · obtain ⟨j, rfl⟩ := mem_pl E N hp; exact ⟨(pl_od E N j).1, (pl_od E N j).2.2⟩
  · apply inj
    funext i
    have := q _ (pl_mem E N (.inl (i, false)))
    simp only [fv_pl] at this; exact this
  · obtain ⟨A, PA, fin⟩ := planar O (V y) a pa ha hc
    obtain ⟨v, sv, k⟩ := lay_solve E N h PA
    obtain ⟨y', rfl⟩ := all v sv
    exact ⟨y', fin _ (fv_fr E sv.bd) k⟩

end

end PT4.Gf

end

section

open Module PT4.Red PT4.Arith PT4.Cls
namespace PT4.Topo

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4.G
section

variable {Y : Type} {P : (Y → ℝ) → Prop} (hP : Alg P)
include hP

theorem col_P {N1 : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p < N1) {fr : Y → ℤ → ℝ} (hf : ∀ y, Fr (fr y)) (h : ∀ p, P fun y => fr y p) {t : ℕ} (ht : t < N1 + S.card + 100 + 1) :
    P fun y => col N1 (XS S (fr y)) t := by
  rcases isEmpty_or_nonempty Y with _ | ⟨⟨y0⟩⟩
  · have := hP.zero
    convert this using 1
  have e : (fun y => col N1 (XS S (fr y)) t) = fun y => vl (fr y) (xi (col N1 (XS S (fr y0)) t)) := funext fun y => by
    rw [← cd_eq (hf y) (hf y0) hS ht]
    exact (col_code (hf y) hS (by simp only [nn, card_XS (hf y)]; exact ht)).1
  rw [e]; exact vl_P hP h _

end

end PT4.Topo

end

section

open Module PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo
namespace PT4.Nil

section

variable {Y : Type} {ι : Type} {N1 M1 c : ℕ} {X : Y → Finset ℝ} {C : Y → ι → Ell}
/-- the coefficients of all caps are in the class (`EE_P` of `Library/Universal/Top.lean` with the weaker hypotheses that its proof uses) -/
theorem EE_P' (hg : ∀ y, PT4.Arith.Good N1 (X y)) (hk : ∀ y, (X y).card = c) {P : (Y → ℝ) → Prop} (hP : Alg P) (hc : ∀ t, t < N1 + c + 100 + 1 → P fun y => col N1 (X y) t) (hC : ∀ i, EP P fun y => C y i) :
    ∀ κ, EP P fun y => EE N1 M1 c (X y) (C y) κ := by
  have lt : ∀ y a b, a < b → b < N1 + c + 100 + 1 → col N1 (X y) a < col N1 (X y) b := fun y a b hab hb =>
    col_mono (hg y) hab (by simp only [nn, hk y]; exact hb)
  have ct : ∀ r : ℝ, r ∈ (algebraMap ℚ ℝ).fieldRange → P fun _ => r := fun r hr => hP.const hr
  rintro (i | ⟨d, hd⟩)
  · exact hC i
  · show EP P fun y => cap0 N1 M1 (X y) d
    rcases d with ⟨z, s⟩ | j | j | ⟨t, s⟩ | i | i | _ | _ | _
    case cdom =>
      obtain ⟨h1, h2⟩ : 1 ≤ t ∧ t ≤ N1 + c + 99 := hd
      have p0 := hc (t - 1) (by omega)
      have p1 := hc t (by omega)
      have p2 := hc (t + 1) (by omega)
      have k : ∀ y, (col N1 (X y) t - col N1 (X y) (t - 1)) * (col N1 (X y) (t + 1) - col N1 (X y) t) ≠ 0 := fun y =>
        (mul_pos (sub_pos.2 (lt y _ _ (by omega) (by omega))) (sub_pos.2 (lt y _ _ (by omega) (by omega)))).ne'
      have pk := hP.mul (hP.sub p1 p0) (hP.sub p2 p1)
      have four : P fun _ => (4 : ℝ) := by simpa using hP.nat 4
      have two : P fun _ => (2 : ℝ) := by simpa using hP.nat 2
      simp only [cap0, hk]
      refine ⟨hP.div hP.one pk k, ct _ ?_, hP.add (hP.div (hP.pow (hP.sub p2 p0) 2) (hP.mul four pk) fun y => mul_ne_zero (by norm_num) (k y)) (ct _ ?_), hP.div (hP.add p0 p2) two fun _ => by norm_num, ct _ ?_⟩ <;>
      repeat' first | apply natCast_mem | apply ofNat_mem | apply one_mem | apply div_mem | apply add_mem
    all_goals
      constructor <;> refine ct _ ?_ <;> (try dsimp only [cap0, eD, eD', eX, eX']) <;>
      repeat' first | apply natCast_mem | apply ofNat_mem | apply one_mem | apply div_mem | apply add_mem

end

section

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] (E : ES I K R) (N : ℕ)
/-- values in (0,1) that satisfy the sums -/
def Lw : Set (I → ℝ) := {v | (∀ i, 0 < v i ∧ v i < 1) ∧ ∀ k, v (E.a k) + v (E.b k) = v (E.c k) + E.g k}

/-- the defect of a square step -/
noncomputable def dfc (v : I → ℝ) (r : R) : ℝ := 3 / 2 * ((2 + v (E.u r)) ^ 2 + (-2 + v (E.m r)) ^ 2) - 14 - v (E.w r)

variable {E}
theorem lay_e (v : I → ℝ) (r : R) : fv E v ((lay E N).e r + 2) = v (E.u r) ∧ fv E v ((lay E N).e r + 14) = v (E.w r) ∧ fv E v ((lay E N).e r - 2) = v (E.m r) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (congrArg (fv E v) ?_).trans (fv_s E v (.inr r) .y); simp only [lay, sl, PT4.Gf.off]; push_cast; ring
  · refine (congrArg (fv E v) ?_).trans (fv_s E v (.inr r) .z); simp only [lay, sl, PT4.Gf.off]; push_cast; ring
  · refine (congrArg (fv E v) ?_).trans (fv_s E v (.inr r) .x); simp only [lay, sl, PT4.Gf.off]; push_cast; ring

/-- the chord caps need the sums only -/
theorem lw_ch (h : E.Ok) {v : I → ℝ} (hv : v ∈ Lw E) (q : Qc' I K R) :
    Ch (vl (fv E v) ((lay E N).o1 q)) (vl (fv E v) ((lay E N).o2 q)) (vl (fv E v) ((lay E N).o3 q)) (vl (fv E v) ((lay E N).o4 q)) := by
  have m := vl_mono (fv_fr E hv.1)
  have O := lay_ok E N h
  refine ⟨m (O.ord q).1, m (O.ord q).2.1, m (O.ord q).2.2, ?_, ?_⟩
  · rcases q with ⟨i, s⟩ | ⟨t, s, b⟩ | k
    · cases s <;> simp only [lay, o1, o2, o3, o4] <;> simp only [vl_even, vl_odd, fv_h, fv_h4] <;> push_cast <;> ring
    · simp only [lay, o1, o2, o3, o4]; simp only [vl_even, vl_odd, fv_h, fv_s]; push_cast; ring
    · have := hv.2 k
      simp only [lay, o1, o2, o3, o4]; simp only [vl_even, vl_odd, fv_s, ES.nt]; simp only [sl, PT4.Gf.off]; push_cast; linarith
  · rcases q with ⟨i, s⟩ | ⟨t, s, b⟩ | k
    · have := hv.1 i
      cases s <;> simp only [lay, o1, o2, o3, o4] <;> simp only [vl_even, vl_odd, fv_h, fv_h4] <;> push_cast <;> linarith
    · have := hv.1 (E.nt t s)
      have a : (sl I t s : ℝ) - hp (E.nt t s) + 3 ≤ 3 * (cm E t s b - hp (E.nt t s)) := by exact_mod_cast (cm_bd E t s b).2.2
      simp only [lay, o1, o2, o3, o4]; simp only [vl_even, vl_odd, fv_h, fv_s]; push_cast; linarith
    · have a1 := hv.1 (E.a k); have a2 := hv.1 (E.b k); have a3 := hv.1 (E.c k)
      have g : (0 : ℝ) ≤ E.g k := by rcases h.g01 k with q | q <;> rw [q] <;> norm_num
      simp only [lay, o1, o2, o3, o4]; simp only [vl_even, vl_odd, fv_s, ES.nt]; simp only [sl, PT4.Gf.off]; push_cast; linarith

/-- the columns and the caps of a point -/
noncomputable abbrev Xv (E : ES I K R) (N : ℕ) (v : I → ℝ) : Finset ℝ := XS (lay E N).S (fv E v)

noncomputable abbrev Cv (E : ES I K R) (N : ℕ) (v : I → ℝ) : Qc' I K R ⊕ R → Ell := (lay E N).C (fv E v)

/-- THE RIM VALUES: a rim value at the solution v0 is 0 at all points where the sums hold, or it is there 2/3 of the defect of one square step -/
theorem rim_val (h : E.Ok) {v0 : I → ℝ} (h0 : E.Sl v0) (n0 : E.Nr v0) (κ : (Qc' I K R ⊕ R) ⊕ {d : Ix0 // d.Ok (lay E N).N1 (lay E N).M1 (lay E N).S.card}) {t : ℕ} (ht : t < (lay E N).N1 + (lay E N).S.card + 100 + 1) (r : ℕ)
    (z : (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) κ).F (col (lay E N).N1 (Xv E N v0) t) r = 0) :
    (∀ v ∈ Lw E, (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).F (col (lay E N).N1 (Xv E N v) t) r = 0) ∨
    ∃ s, ∀ v ∈ Lw E, (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).F (col (lay E N).N1 (Xv E N v) t) r = 2 / 3 * dfc E v s := by
  have O := lay_ok E N h
  have V := lay_val E N h h0 n0
  have f0 := fv_fr E h0.bd
  have l0 : v0 ∈ Lw E := ⟨h0.bd, h0.ln⟩
  have t0 : t < nn (lay E N).N1 (Xv E N v0) := by simp only [nn, card_XS f0]; exact ht
  -- the code of the column
  have cc : ∀ v ∈ Lw E, col (lay E N).N1 (Xv E N v) t = vl (fv E v) (xi (col (lay E N).N1 (Xv E N v0) t)) := fun v hv => by
    have fv := fv_fr E hv.1
    rw [cd_eq f0 fv O.slt ht]
    exact (col_code fv O.slt (by simp only [nn, card_XS fv]; exact ht)).1
  have cd := (col_code f0 O.slt t0).2
  rcases κ with (q | s) | d
  · left
    intro v hv
    have z0 : (chord (vl (fv E v0) ((lay E N).o1 q)) (vl (fv E v0) ((lay E N).o2 q)) (vl (fv E v0) ((lay E N).o3 q)) ((lay E N).T (.inl q))).F (col (lay E N).N1 (Xv E N v0) t) r = 0 := z
    show (chord (vl (fv E v) ((lay E N).o1 q)) (vl (fv E v) ((lay E N).o2 q)) (vl (fv E v) ((lay E N).o3 q)) ((lay E N).T (.inl q))).F (col (lay E N).N1 (Xv E N v) t) r = 0
    rw [cc v0 l0] at z0
    rw [cc v hv]
    have a := (sgn_ch' f0 (lw_ch N h l0 q) (xi (col (lay E N).N1 (Xv E N v0) t)) r ((lay E N).T (.inl q))).2
    have b := (sgn_ch' (fv_fr E hv.1) (lw_ch N h hv q) (xi (col (lay E N).N1 (Xv E N v0) t)) r ((lay E N).T (.inl q))).2
    rw [Int.cast_natCast] at a b
    exact b.2 (a.1 z0)
  · have z0 : (sqc ((lay E N).e s) (fv E v0 ((lay E N).e s + 2)) (fv E v0 ((lay E N).e s + 14)) ((lay E N).T (.inr s))).F (col (lay E N).N1 (Xv E N v0) t) r = 0 := z
    rw [cc v0 l0] at z0
    have a := (sgn_sq O V s cd r ((lay E N).T (.inr s))).2
    rw [Int.cast_natCast] at a
    have Q := a.1 z0
    -- the value at another point
    have val : ∀ v ∈ Lw E, (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) (.inl (.inr s))).F (col (lay E N).N1 (Xv E N v) t) r =
        (vl (fv E v) (xi (col (lay E N).N1 (Xv E N v0) t)) - (lay E N).e s) * (vl (fv E v) (xi (col (lay E N).N1 (Xv E N v0) t)) - (lay E N).e s - (14 + v (E.w s))) + kq (v (E.u s)) (v (E.w s)) * (((r : ℝ) - (lay E N).T (.inr s)) ^ 2 - 25) := by
      intro v hv
      show (sqc ((lay E N).e s) (fv E v ((lay E N).e s + 2)) (fv E v ((lay E N).e s + 14)) ((lay E N).T (.inr s))).F (col (lay E N).N1 (Xv E N v) t) r = _
      rw [cc v hv, sqc_F, (lay_e N v s).1, (lay_e N v s).2.1]
    generalize xi (col (lay E N).N1 (Xv E N v0) t) = y at *
    have sq : ∀ b : ℤ, ((r : ℤ) - (lay E N).T (.inr s) = b ∨ (r : ℤ) - (lay E N).T (.inr s) = -b) → ((r : ℝ) - (lay E N).T (.inr s)) ^ 2 = (b : ℝ) ^ 2 := by
      intro b hb
      have : ((r : ℝ) - (lay E N).T (.inr s)) = (((r : ℤ) - (lay E N).T (.inr s) : ℤ) : ℝ) := by push_cast; ring
      rw [this]
      rcases hb with hb | hb <;> rw [hb] <;> push_cast <;> ring
    rcases Q with ⟨q1, q2⟩ | ⟨q1 | q1, q2⟩ | ⟨q1, q2⟩
    · right
      refine ⟨s, fun v hv => ?_⟩
      have e : y = 2 * ((lay E N).e s - 2) + 1 := by omega
      have um := h.um v hv.1 hv.2 s
      rw [val v hv, sq 1 q2, e, vl_odd, (lay_e N v s).2.2]
      unfold dfc kq
      rw [um]; push_cast; ring
    · left
      intro v hv
      have e : y = 2 * (lay E N).e s := by omega
      rw [val v hv, sq 5 q2, e, vl_even]; push_cast; ring
    · left
      intro v hv
      have e : y = 2 * ((lay E N).e s + 14) + 1 := by omega
      rw [val v hv, sq 5 q2, e, vl_odd, (lay_e N v s).2.1]; push_cast; ring
    · left
      intro v hv
      have e : y = 2 * ((lay E N).e s + 2) + 1 := by omega
      rw [val v hv, sq 7 q2, e, vl_odd, (lay_e N v s).1]
      unfold kq; push_cast; ring
  · left
    intro v hv
    have fv := fv_fr E hv.1
    exact (c0_same (good_XS f0 O.slt) (good_XS fv O.slt) (by rw [card_XS f0, card_XS fv]) t0 (cd_eq f0 fv O.slt ht) (by rw [card_XS f0]; exact d.2) r).2.1 z

/-- the grid of the layout -/
theorem lay_grid (h : E.Ok) {v0 : I → ℝ} (h0 : E.Sl v0) (n0 : E.Nr v0) :
    Sys0 (lay E N).N1 (lay E N).M1 (Xv E N v0) (Cv E N v0) ∧ (Xv E N v0).card = (lay E N).S.card ∧
    Grid ((lay E N).N1 + (lay E N).S.card + 100 + 1) (mm (lay E N).M1) (col (lay E N).N1 (Xv E N v0)) (fun k => (k : ℝ)) (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0)) := by
  have O := lay_ok E N h
  have V := lay_val E N h h0 n0
  have f0 := fv_fr E h0.bd
  exact ⟨Dat.sys O V, card_XS f0 _, grid_of f0 O.slt O.sod (Dat.sys O V) (Dat.code O V) (Dat.far O) (card_XS f0 _)⟩

theorem lay_small {v : I → ℝ} (h : E.Ok) (hv : v ∈ Lw E) : ∀ t : ℕ, t ≤ 4 → col (lay E N).N1 (Xv E N v) t = t := by
  have O := lay_ok E N h
  have f := fv_fr E hv.1
  refine PT4.Eng.small_of_big (good_XS f O.slt) fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := mem_XS.1 hx
  obtain ⟨j, rfl⟩ := mem_pl E N hp
  rw [vl_odd]
  have h4 : (4 : ℝ) ≤ ((pl j : ℤ) : ℝ) := by exact_mod_cast (pl_od E N j).1
  linarith [(f (pl j : ℤ)).1]

end

end PT4.Nil

end

section

open Module Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false
namespace PT4.Pu3

open PT4Fin
section

variable {ι : Type} [Fintype ι] {v : ι → Fin 3 → ℝ}
open Classical in

/-- the images of P under the linear maps, with factors -/
noncomputable def Th (a : Fct v → R4) (i₀ : ι) (q : Param v i₀) : X v :=
  (fun i => (if h : i ≠ i₀ then q.2.1 ⟨i, h⟩ else 1) • (Matrix.of q.1 *ᵥ co (hom v i)), fun F => q.2.2 F • (a F ᵥ* (Matrix.of q.1).adjugate))

theorem Th_contDiff (a : Fct v → R4) (i₀ : ι) : ContDiff ℝ 1 (Th (v := v) a i₀) := by
  have h0 : ∀ i j, ContDiff ℝ 1 fun q : Param v i₀ => Matrix.of q.1 i j := fun i j => by
    show ContDiff ℝ 1 fun q : Param v i₀ => q.1 i j
    fun_prop
  refine ContDiff.prodMk (contDiff_pi.2 fun i => contDiff_pi.2 fun k => ?_) (contDiff_pi.2 fun F => contDiff_pi.2 fun k => ?_)
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine ContDiff.mul ?_ (ContDiff.sum fun j _ => (h0 k j).mul contDiff_const)
    by_cases h : i ≠ i₀
    · simp only [dite_eq_left h]; fun_prop
    · simp only [dite_eq_right h]; exact contDiff_const
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct]
    refine ContDiff.mul (by fun_prop) (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_adj _ h0 j k))

/-- projective uniqueness: the solutions near P are values of the polynomial map -/
theorem mem_range (hU : ProjectivelyUnique v) (a : Fct v → R4) (H : Forms v fun F => fm (a F)) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤) (i₀ : ι) (t : Tm v)
    (h1 : IsPolytope (aff t)) (h2 : IsCombIso v (aff t) (Equiv.refl ι)) : t.1 ∈ Set.range (Th (v := v) a i₀) := by
  classical
  obtain ⟨g, k, hg⟩ := hU ι (aff t) h1 (Equiv.refl ι) h2
  let c : ι → ℝ := fun i => t.1.1 i 0 / k i
  have hc : ∀ i, 0 < c i := fun i => div_pos (t.2.2 i) (hg i).1
  have hx : ∀ i, t.1.1 i = c i • co (g (hom v i)) := fun i => by
    have h3 : g (hom v i) = k i • ((1, aff t i) : Eh 3) := (hg i).2
    rw [h3, map_smul, aff_hom, smul_smul, smul_smul]
    have h4 := (hg i).1.ne'
    have h5 := (t.2.2 i).ne'
    have : c i * (k i * (t.1.1 i 0)⁻¹) = 1 := by simp only [c]; field_simp
    rw [← mul_assoc] at this
    rw [mul_assoc, ← mul_assoc, this, one_smul]
  let f : R4 ≃ₗ[ℝ] R4 := co.symm.trans (g.trans co)
  let M : Matrix (Fin 4) (Fin 4) ℝ := c i₀ • LinearMap.toMatrix' f.toLinearMap
  let M' : Matrix (Fin 4) (Fin 4) ℝ := (c i₀)⁻¹ • LinearMap.toMatrix' f.symm.toLinearMap
  have hM : ∀ z, M *ᵥ co z = c i₀ • co (g z) := fun z => by
    simp only [M]
    rw [Matrix.smul_mulVec, LinearMap.toMatrix'_mulVec]
    show c i₀ • co (g (co.symm (co z))) = _
    rw [co.symm_apply_apply]
  have hMM : M * M' = 1 := by
    simp only [M, M']
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (hc i₀).ne', one_smul, ← LinearMap.toMatrix'_comp,
      show f.toLinearMap ∘ₗ f.symm.toLinearMap = LinearMap.id from LinearMap.ext fun z => f.apply_symm_apply z, LinearMap.toMatrix'_id]
  have hdet : M.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hMM
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hform : ∀ F : Fct v, ∃ e : ℝ, t.1.2 F ᵥ* M = e • a F := fun F => by
    obtain ⟨e, he⟩ := form_unique _ F.2.2 (fm (a F)) (fm (t.1.2 F ᵥ* M)) (H.ne hs F) (zero_on_span v F.1 _ fun i hi => (H.zr F i).2 hi) (zero_on_span v F.1 _ fun i hi => by
      rw [fm_apply, ← Matrix.dotProduct_mulVec]
      show t.1.2 F ⬝ᵥ (M *ᵥ co (hom v i)) = 0
      have h3 : t.1.2 F ⬝ᵥ t.1.1 i = 0 := congrFun t.2.1 ⟨(i, F), hi⟩
      rw [hx, dotProduct_smul, smul_eq_mul] at h3
      rw [hM, dotProduct_smul, (mul_eq_zero.1 h3).resolve_left (hc i).ne', smul_zero])
    exact ⟨e, fm.injective (by rw [he, map_smul])⟩
  choose e he using hform
  refine ⟨(M, fun i => c i.1 / c i₀, fun F => e F / M.det), ?_⟩
  apply Prod.ext
  · funext i
    show (if h : i ≠ i₀ then c i / c i₀ else 1) • (M *ᵥ co (hom v i)) = t.1.1 i
    rw [hM, hx i, smul_smul]
    congr 1
    by_cases h : i ≠ i₀
    · rw [dite_eq_left h, div_mul_cancel₀ _ (hc i₀).ne']
    · rw [dite_eq_right h, one_mul, not_not.1 h]
  · funext F
    show (e F / M.det) • (a F ᵥ* M.adjugate) = t.1.2 F
    have h3 : (t.1.2 F ᵥ* M) ᵥ* M.adjugate = M.det • t.1.2 F := by
      rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
    rw [he, Matrix.smul_vecMul] at h3
    rw [div_eq_inv_mul, mul_smul, h3, smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-! ## 3. The bound -/

/-- the dimension count -/
theorem dim_le (hv : IsPolytope v) (hU : ProjectivelyUnique v) : 4 * Fintype.card ι + 4 * Fintype.card (Fct v) ≤ Fintype.card (Pr v) + (15 + Fintype.card ι + Fintype.card (Fct v)) := by
  classical
  have hs := span_of_affine v hv.1
  obtain ⟨h, H'⟩ := exists_forms v
  obtain ⟨a, ha⟩ : ∃ a : Fct v → R4, (fun F => fm (a F)) = h := ⟨fun F => fm.symm (h F), by funext F; exact fm.apply_symm_apply _⟩
  have H : Forms v fun F => fm (a F) := by rw [ha]; exact H'
  have hι : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    rw [Set.range_eq_empty, Submodule.span_empty] at hs
    have := finrank_Eh 3
    rw [← finrank_top, ← hs, finrank_bot] at this
    omega
  obtain ⟨i₀⟩ := hι
  let D := Dp (base v a)
  let K : Submodule ℝ (X v) := LinearMap.ker D.toLinearMap
  obtain ⟨p0, hp0⟩ := K.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 K.injective_subtype)
  let p : X v →L[ℝ] K := LinearMap.toContinuousLinearMap p0
  have hp : ∀ z : K, p z.1 = z := fun z => LinearMap.congr_fun hp0 z
  let G : X v → (Pr v → ℝ) × K := fun y => (Psi y, p (y - base v a))
  have hG : HasStrictFDerivAt G (D.prod p) (base v a) := by
    refine (hasDeriv_Psi _).prodMk ?_
    have := p.hasStrictFDerivAt.comp (base v a) ((hasStrictFDerivAt_id (𝕜 := ℝ) (base v a)).sub_const (base v a))
    exact this
  have hGs : LinearMap.range (D.prod p).toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨r, n⟩
    obtain ⟨y, hy⟩ := LinearMap.range_eq_top.1 (jac_surj hv a H) r
    have hy : D y = r := hy
    refine ⟨y - (p y).1 + n.1, ?_⟩
    have h1 : D (p y).1 = 0 := (p y).2
    have h2 : D n.1 = 0 := n.2
    refine Prod.ext ?_ ?_
    · show D (y - (p y).1 + n.1) = r
      rw [map_add, map_sub, h1, h2, hy, sub_zero, add_zero]
    · show p (y - (p y).1 + n.1) = n
      rw [map_add, map_sub, hp, hp, sub_self, zero_add]
  have hmap := hG.map_nhds_eq_of_surj hGs
  have hG0 : G (base v a) = (0, 0) := by
    simp only [G]; rw [(base_mem a H).1, sub_self, map_zero]
  -- near P all solutions are values of the polynomial map
  have hnear : ∀ᶠ y in 𝓝 (base v a), Psi y = 0 → y ∈ Set.range (Th (v := v) a i₀) := by
    have h1 := near hv a H
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    have h2 : ∀ᶠ y in 𝓝 (base v a), ∀ i, 0 < y.1 i 0 := by
      rw [eventually_all]
      intro i
      have hc : Continuous fun y : X v => y.1 i 0 := by fun_prop
      exact hc.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds ((base_mem a H).2 i))
    filter_upwards [h1, h2] with y h3 h4 h5
    obtain ⟨h6, h7⟩ := h3 ⟨y, h5, h4⟩ rfl
    exact mem_range hU a H hs i₀ ⟨y, h5, h4⟩ h6 h7
  let Q : Param v i₀ → K := fun q => p (Th (v := v) a i₀ q - base v a)
  have hQ : Set.range Q ∈ 𝓝 (0 : K) := by
    have h1 : G '' {y | Psi y = 0 → y ∈ Set.range (Th (v := v) a i₀)} ∈ 𝓝 ((0, 0) : (Pr v → ℝ) × K) := by
      rw [← hG0, ← hmap]; exact image_mem_map hnear
    have h2 : Continuous fun n : K => ((0, n) : (Pr v → ℝ) × K) := by fun_prop
    refine mem_of_superset (h2.continuousAt.preimage_mem_nhds h1) ?_
    rintro n ⟨y, hy, hyn⟩
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hyn
    obtain ⟨q, rfl⟩ := hy h3
    exact ⟨q, h4⟩
  have hQc : ContDiff ℝ 1 Q := p.contDiff.comp ((Th_contDiff a i₀).sub contDiff_const)
  have hle : finrank ℝ K ≤ finrank ℝ (Param v i₀) := by
    by_contra hlt
    have hd := (hQc.differentiable one_ne_zero).dense_compl_range_of_finrank_lt_finrank (not_le.1 hlt)
    obtain ⟨n, hn1, hn2⟩ := hd.inter_nhds_nonempty hQ
    exact hn1 hn2
  have e0 : ∀ (κ : Type) [Fintype κ], finrank ℝ (κ → R4) = 4 * Fintype.card κ := fun κ _ => by
    rw [Module.finrank_pi_fintype]; simp [mul_comm]
  have e1 : finrank ℝ (Param v i₀) = 16 + ((Fintype.card ι - 1) + Fintype.card (Fct v)) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, e0, Fintype.card_fin]
    congr 2
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have e2 : finrank ℝ (X v) = 4 * Fintype.card ι + 4 * Fintype.card (Fct v) := by
    rw [Module.finrank_prod, e0, e0]
  have e3 := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
  have e4 : finrank ℝ (LinearMap.range D.toLinearMap) = Fintype.card (Pr v) := by
    rw [jac_surj hv a H, finrank_top, Module.finrank_fintype_fun_eq_card]
  have e5 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  rw [e4, e2] at e3
  have e6 : finrank ℝ K = finrank ℝ (LinearMap.ker D.toLinearMap) := rfl
  omega

/-- **A projectively unique 3-polytope has f0 + f2 <= 11.** -/
theorem bound (hv : IsPolytope v) (hU : ProjectivelyUnique v) : Fintype.card ι + Fintype.card (Fct v) ≤ 11 := by
  classical
  have h1 := dim_le hv hU
  have h2 := total_le hv (Finset.univ : Finset (Fct v))
  have h3 : inc (Finset.univ : Finset ι) (Finset.univ : Finset (Fct v)) = Fintype.card (Pr v) := by
    rw [Fintype.card_subtype]
    unfold inc
    rw [Finset.univ_product_univ]
  rw [h3, Finset.card_univ] at h2
  omega

end

end PT4.Pu3

end

section

open Module
namespace PT4.Rig

section base

variable {ι : Type} {E : Type} [AddCommGroup E] [Module ℝ E]
/-- `K` is a face: the zero set of a form that is `≥ 0` on all points -/
def Fc (x : ι → E) (K : Set ι) : Prop := ∃ h : Dual ℝ E, (∀ i, 0 ≤ h (x i)) ∧ ∀ i, h (x i) = 0 ↔ i ∈ K

-- it is the theorem PT4.Pu3.form_zero of `Library/Mirror/FinFold.lean`
theorem mem_sp (x : ι → E) {K : Set ι} {i : ι} (hi : i ∈ K) : x i ∈ Submodule.span ℝ (x '' K) := Submodule.subset_span ⟨i, hi, rfl⟩

/-- a large multiple of `b ≥ 0` makes the sum positive where `b` is not zero -/
theorem large {κ : Type} [Finite κ] (a b : κ → ℝ) (hb : ∀ k, 0 ≤ b k) : ∃ c : ℝ, 0 ≤ c ∧ ∀ k, b k ≠ 0 → 0 < a k + c * b k := by
  have h : ∀ᶠ c in Filter.atTop, ∀ k, b k ≠ 0 → 0 < a k + c * b k := by
    rw [Filter.eventually_all]
    intro k
    by_cases h0 : b k = 0
    · exact Filter.Eventually.of_forall fun c h => absurd h0 h
    · have hp : 0 < b k := lt_of_le_of_ne (hb k) (Ne.symm h0)
      have := (Filter.tendsto_id.atTop_mul_const hp).eventually_gt_atTop (-(a k))
      filter_upwards [this] with c hc _
      have hc' : -(a k) < c * b k := hc
      linarith
  obtain ⟨c, hc, h1⟩ := ((Filter.eventually_ge_atTop (0 : ℝ)).and h).exists
  exact ⟨c, hc, h1⟩

end base

end PT4.Rig

end

section

open Module
namespace PT4.Rig

section star

variable {ι : Type} {E : Type} [AddCommGroup E] [Module ℝ E]
/-- the points of a face in the span of the face -/
def res (x : ι → E) (F : Set ι) : F → Submodule.span ℝ (x '' F) := fun i => ⟨x i, mem_sp x i.2⟩

/-- a face of a face is a face -/
theorem face_res [Finite ι] {x : ι → E} {F : Set ι} (hF : Fc x F) {R : Set F} (hR : Fc (res x F) R) : Fc x (Subtype.val '' R) := by
  obtain ⟨f, f1, f2⟩ := hF
  obtain ⟨h', h1, h2⟩ := hR
  obtain ⟨h, hh⟩ := LinearMap.exists_extend h'
  have e : ∀ i : F, h (x i) = h' (res x F i) := fun i => by rw [← hh]; rfl
  obtain ⟨c, _, hc⟩ := large (fun i => h (x i)) (fun i => f (x i)) f1
  have ev : ∀ i, (h + c • f) (x i) = h (x i) + c * f (x i) := fun i => by rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have on : ∀ i (hi : i ∈ F), (h + c • f) (x i) = h' (res x F ⟨i, hi⟩) := fun i hi => by rw [ev, (f2 i).2 hi, mul_zero, add_zero]; exact e ⟨i, hi⟩
  have off : ∀ i, i ∉ F → 0 < (h + c • f) (x i) := fun i hi => by rw [ev]; exact hc i fun h => hi ((f2 i).1 h)
  refine ⟨h + c • f, fun i => ?_, fun i => ⟨fun h0 => ?_, ?_⟩⟩
  · by_cases hi : i ∈ F
    · rw [on i hi]; exact h1 _
    · exact (off i hi).le
  · by_cases hi : i ∈ F
    · rw [on i hi] at h0; exact ⟨⟨i, hi⟩, (h2 _).1 h0, rfl⟩
    · exact absurd h0 (off i hi).ne'
  · rintro ⟨⟨j, hj⟩, hjR, rfl⟩
    show (h + c • f) (x j) = 0
    rw [on j hj]; exact (h2 _).2 hjR

end star

end PT4.Rig

end

section

namespace PT4.Bip

export PT4.G (Real)

end PT4.Bip

open Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace PT4.Bip

open PT4Fin PT4.Pu3
open PT4.G (FaceAs Real)
section

variable {V I : Type} [Fintype V] [Fintype I] {n : ℕ}
theorem fc_face {d : ℕ} (w : V → Fin d → ℝ) (Z : Set V) : PT4.Rig.Fc (hom w) Z ↔ IsFace w Z := by
  rw [face_iff]
  exact ⟨fun ⟨f, h1, h2⟩ => ⟨f, h1, Set.ext fun i => (h2 i).symm⟩, fun ⟨f, h1, h2⟩ => ⟨f, h1, fun i => by rw [h2]; rfl⟩⟩

theorem fc_hf {ι E : Type} [AddCommGroup E] [Module ℝ E] (x : ι → E) (Z : Set ι) : PT4.Rig.Fc x Z ↔ HF x Z :=
  ⟨fun ⟨f, h1, h2⟩ => HF.mk' f h1 h2, fun h => h.form⟩

/-- the shape of a facet -/
theorem facet_shape {w : V → Fin (n + 1) → ℝ} (hw : IsPolytope w) {e : I → V} (he : Function.Injective e) (hZ : IsFace w (Set.range e))
    (hr : finrank ℝ (Submodule.span ℝ (hom w '' Set.range e)) = n + 1) :
    ∃ G : I → Fin n → ℝ, IsPolytope G ∧ FaceAs G w e ∧ ∀ A : Set I, IsFace G A ↔ IsFace w (e '' A) := by
  classical
  set S := Submodule.span ℝ (hom w '' Set.range e) with hS
  let x : I → S := fun i => ⟨hom w (e i), PT4.Rig.mem_sp _ ⟨i, rfl⟩⟩
  -- faces of the family in the span
  have fx : ∀ A : Set I, HF x A ↔ IsFace w (e '' A) := fun A => by
    rw [← fc_hf, ← fc_face]
    constructor
    · rintro ⟨f, h1, h2⟩
      let R : Set (Set.range e) := {j | ∃ i ∈ A, e i = j.1}
      have hR : PT4.Rig.Fc (PT4.Rig.res (hom w) (Set.range e)) R := by
        refine ⟨f, ?_, ?_⟩
        · rintro ⟨_, i, rfl⟩; exact h1 i
        · rintro ⟨_, i, rfl⟩
          refine (h2 i).trans ⟨fun h => ⟨i, h, rfl⟩, ?_⟩
          rintro ⟨i', h, h'⟩; rwa [← he h']
      have := PT4.Rig.face_res ((fc_face w _).2 hZ) hR
      have e1 : Subtype.val '' R = e '' A := by
        ext j; constructor
        · rintro ⟨_, ⟨i, hi, h⟩, rfl⟩; exact ⟨i, hi, h⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨⟨e i, i, rfl⟩, ⟨i, hi, rfl⟩, rfl⟩
      rwa [e1] at this
    · rintro ⟨f, h1, h2⟩
      exact ⟨f.comp S.subtype, fun i => h1 (e i), fun i => (h2 (e i)).trans he.mem_set_image⟩
  have hx : HP x := by
    refine ⟨?_, fun i => (fx _).2 (by rw [Set.image_singleton]; exact face_vertex w hw.2 _), (fx _).2 (by rw [Set.image_empty]; exact face_empty w)⟩
    have h1 : Set.range x = ((↑) : S → Eh (n + 1)) ⁻¹' (hom w '' Set.range e) := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨i, hi⟩; exact ⟨e i, ⟨i, rfl⟩, congrArg Subtype.val hi⟩
      · rintro ⟨_, ⟨i, rfl⟩, h⟩; exact ⟨i, Subtype.ext h⟩
    rw [h1]; exact Submodule.span_span_coe_preimage
  obtain ⟨A, c, G, hG, hA⟩ := chart (d := n) hr x hx
  refine ⟨G, hG, ⟨he, hZ, S.subtype ∘ₗ A.symm.toLinearMap, fun i => (c i)⁻¹, S.injective_subtype.comp A.symm.injective, fun i => ⟨inv_pos.2 (hA i).1, ?_⟩⟩, fun Z => ?_⟩
  · have h3 : A.symm (hom G i) = (c i)⁻¹ • x i := by
      rw [LinearEquiv.symm_apply_eq, map_smul, (hA i).2, smul_smul, inv_mul_cancel₀ (hA i).1.ne', one_smul]
    show (A.symm (hom G i) : Eh (n + 1)) = _
    rw [h3]; rfl
  · rw [face_hf, ← hf_map x (hom G) A c hA, fx]

end

end PT4.Bip

end

section

open Module PT4.G
namespace PT4.Du

open PT4Fin (IsFacet)

/-- one class with names is projective uniqueness -/
theorem unique_of_card {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v) (h : Nat.card (Cls v) = 1) : PU6.ProjectivelyUnique v := by
  intro κ _ w hw σ hσ
  obtain ⟨w', -, h2⟩ := all_names hw hσ
  have := (Nat.card_eq_one_iff_unique.1 h).1
  exact (h2 (base hv)).1 (Subsingleton.elim _ _)

end PT4.Du

open Module Matrix PT4.Cls PT4.Topo PT4.G
set_option linter.unusedSectionVars false
end

section

open PT4.Arith
namespace PT4.Eng

open PU6 (IsPolytope IsCombIso IsProjIso)
section

variable {Y ι : Type} [Finite ι] {N1 M1 c : ℕ} {X : Y → Finset ℝ} {C : Y → ι → Ell}
/-- the polytope of the point y -/
noncomputable def Input.Q (h : Input N1 M1 c X C) (y : Y) : PT4.Cls.VV ι N1 M1 c → Fin 4 → ℝ := PT4.Cls.Qc N1 M1 c (X y) (C y) (h.card y)

theorem engine_Qc (h : Input N1 M1 c X C) :
    (∀ y, IsPolytope (h.Q y)) ∧ (∀ y y', IsCombIso (h.Q y) (h.Q y') (Equiv.refl _)) ∧
    (∀ y y', IsProjIso (h.Q y) (h.Q y') (Equiv.refl _) ↔ y = y') ∧
    (∀ (y : Y) (κ : Type) [Fintype κ] (w : κ → Fin 4 → ℝ) (σ : PT4.Cls.VV ι N1 M1 c ≃ κ), IsCombIso (h.Q y) w σ → ∃! y', IsProjIso (h.Q y') w σ) ∧
    (∀ (y : Y) (L : Subfield ℝ), (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ) (σ : PT4.Cls.VV ι N1 M1 c ≃ κ),
      IsPolytope w ∧ IsProjIso (h.Q y) w σ ∧ ∀ v l, w v l ∈ L) ↔ ∀ x ∈ X y, x ∈ L) := by
  letI fV : Fintype (PT4.Cls.VV ι N1 M1 c) := Fintype.ofFinite _
  refine ⟨fun y => PT4.Cls.poly_c (h.sys y) _, fun y y' => PT4.Cls.comb (h.sys y) (h.sys y') _ _ (h.grid y) (h.grid y') (h.same y y'),
    fun y y' => ⟨fun q => h.eq_of_proj q, fun e => by subst e; exact PT4.G.proj_refl _⟩, fun y κ _ w σ hσ => ?_, fun y L => ⟨?_, fun hL => ?_⟩⟩
  · obtain ⟨y', hy'⟩ := PT4.Cls.realize X C h.sys h.card h.same y (h.rigid y) w σ hσ
    exact ⟨y', hy', fun y'' h'' => h.eq_of_proj (PT4.Cls.proj_two h'' hy')⟩
  · rintro ⟨κ, _, w, σ, -, hq, hw⟩
    exact down_c (h.sys y) (h.card y) hq L hw
  · exact ⟨PT4.Cls.VV ι N1 M1 c, fV, h.Q y, Equiv.refl _, PT4.Cls.poly_c (h.sys y) _, PT4.G.proj_refl _, PT4.Cls.Qc_in (h.sys y) (h.card y) L hL⟩

end

end PT4.Eng

end

section

namespace PT4.Tower

open PT4.Arith

/-- the caps C0, counted -/
def ixEquiv (N1 M1 k : ℕ) : {c : Ix0 // c.Ok N1 M1 k} ≃
    (Fin (M1 + 99) × Fin 3) ⊕ Fin (M1 + 98) ⊕ Fin (M1 + 97) ⊕ (Fin (N1 + k + 99) × Fin 3) ⊕ Fin (N1 + 98) ⊕ Fin (N1 + 97) ⊕ Fin 3 where
  toFun := fun ⟨c, h⟩ => match c, h with
    | .rdom z s, h => .inl (⟨z - 1, by simp only [Ix0.Ok] at h; omega⟩, s)
    | .rD j, h => .inr (.inl ⟨j - 1, by simp only [Ix0.Ok] at h; omega⟩)
    | .rX j, h => .inr (.inr (.inl ⟨j - 2, by simp only [Ix0.Ok] at h; omega⟩))
    | .cdom t s, h => .inr (.inr (.inr (.inl (⟨t - 1, by simp only [Ix0.Ok] at h; omega⟩, s))))
    | .cD i, h => .inr (.inr (.inr (.inr (.inl ⟨i - 1, by simp only [Ix0.Ok] at h; omega⟩))))
    | .cX i, h => .inr (.inr (.inr (.inr (.inr (.inl ⟨i - 2, by simp only [Ix0.Ok] at h; omega⟩)))))
    | .L1, _ => .inr (.inr (.inr (.inr (.inr (.inr 0)))))
    | .L2, _ => .inr (.inr (.inr (.inr (.inr (.inr 1)))))
    | .L3, _ => .inr (.inr (.inr (.inr (.inr (.inr 2)))))
  invFun := fun y => match y with
    | .inl (z, s) => ⟨.rdom (z + 1) s, by simp only [Ix0.Ok]; omega⟩
    | .inr (.inl j) => ⟨.rD (j + 1), by simp only [Ix0.Ok]; omega⟩
    | .inr (.inr (.inl j)) => ⟨.rX (j + 2), by simp only [Ix0.Ok]; omega⟩
    | .inr (.inr (.inr (.inl (t, s)))) => ⟨.cdom (t + 1) s, by simp only [Ix0.Ok]; omega⟩
    | .inr (.inr (.inr (.inr (.inl i)))) => ⟨.cD (i + 1), by simp only [Ix0.Ok]; omega⟩
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) => ⟨.cX (i + 2), by simp only [Ix0.Ok]; omega⟩
    | .inr (.inr (.inr (.inr (.inr (.inr 0))))) => ⟨.L1, trivial⟩
    | .inr (.inr (.inr (.inr (.inr (.inr 1))))) => ⟨.L2, trivial⟩
    | .inr (.inr (.inr (.inr (.inr (.inr 2))))) => ⟨.L3, trivial⟩
  left_inv := by
    rintro ⟨c, h⟩
    cases c with
    | rdom z s => exact Subtype.ext (by show Ix0.rdom (z - 1 + 1) s = _; rw [Nat.sub_add_cancel h.1])
    | rD j => exact Subtype.ext (by show Ix0.rD (j - 1 + 1) = _; rw [Nat.sub_add_cancel h.1])
    | rX j => exact Subtype.ext (by show Ix0.rX (j - 2 + 2) = _; rw [Nat.sub_add_cancel h.1])
    | cdom t s => exact Subtype.ext (by show Ix0.cdom (t - 1 + 1) s = _; rw [Nat.sub_add_cancel h.1])
    | cD i => exact Subtype.ext (by show Ix0.cD (i - 1 + 1) = _; rw [Nat.sub_add_cancel h.1])
    | cX i => exact Subtype.ext (by show Ix0.cX (i - 2 + 2) = _; rw [Nat.sub_add_cancel h.1])
    | L1 => rfl
    | L2 => rfl
    | L3 => rfl
  right_inv := by
    rintro (⟨z, s⟩ | j | j | ⟨t, s⟩ | i | i | l)
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · fin_cases l <;> rfl

theorem card_Ix0 (N1 M1 k : ℕ) : Nat.card {c : Ix0 // c.Ok N1 M1 k} = 5 * (N1 + M1) + 3 * k + 987 := by
  rw [Nat.card_congr (ixEquiv N1 M1 k)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

end PT4.Tower

end

section

open PT4.Gf PU6
namespace PT4.Lg

/-! ## 1. The vertex count of the host -/
theorem card_VV (ι : Type) [Finite ι] (N1 M1 c : ℕ) : Nat.card (PT4.Cls.VV ι N1 M1 c) = 6 * (N1 + M1) + 4 * c + Nat.card ι + 1189 := by
  have h1 : Nat.card (ZMod (N1 + c + 100 + 1)) = N1 + c + 101 := by rw [Nat.card_zmod]
  have h2 : Nat.card (ZMod (PT4.Arith.mm M1)) = M1 + 101 := by rw [Nat.card_zmod]
  have : Finite {d : PT4.Arith.Ix0 // d.Ok N1 M1 c} := Finite.of_equiv _ (PT4.Tower.ixEquiv N1 M1 c).symm
  rw [PT4.Cls.VV, Nat.card_sum, Nat.card_sum, Nat.card_sum, h1, h2, PT4.Tower.card_Ix0]
  omega

/-- THE VERTEX COUNT OF THE LAYOUT: with i names, s sums and r square steps -/
theorem card_lay {I K R : Type} [Fintype I] [Fintype K] [Fintype R] (E : ES I K R) (N : ℕ) :
    Nat.card (PT4.Cls.VV (Qc' I K R ⊕ R) (lay E N).N1 (lay E N).M1 (lay E N).S.card) =
      6 * N + 659 * Fintype.card I + 1435 * Fintype.card K + 1435 * Fintype.card R + 2485 := by
  rw [card_VV]
  have e1 : (lay E N).N1 = N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 100 := rfl
  have e2 : (lay E N).M1 = 20 * Fintype.card (Qc' I K R ⊕ R) + 20 := rfl
  have e3 : (lay E N).S.card = Fintype.card (Jc I K R) := by
    show (Finset.univ.image (pl : Jc I K R → ℕ)).card = _
    rw [Finset.card_image_of_injective _ pl_inj, Finset.card_univ]
  have t : Fintype.card Th = 3 := rfl
  rw [e1, e2, e3, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, t]
  ring

end PT4.Lg

end

section

open Module PT4.GConv
namespace PT4.Fd

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4.G
open PT4Fin (Eh hom IsFacet)
section cone

variable {V E E' : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
variable [FiniteDimensional ℝ E]
/-- FORMS FOR ALL FACETS GIVE ALL FACES. v a polytope, x vectors with the names of v in a space of dimension at most d + 1, and for each facet Z of v a form that is 0 on Z and
positive off Z. Then x has the faces of v, x spans, and each form that is ≥ 0 on x is a combination of these forms with coefficients ≥ 0. -/
theorem faces_of_facets [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (hE : finrank ℝ E ≤ d + 1) {x : V → E} (φ : Fac v → Dual ℝ E)
    (h0 : ∀ Z, ∀ i ∈ Z.1, φ Z (x i) = 0) (h1 : ∀ Z i, i ∉ Z.1 → 0 < φ Z (x i)) (hs : Submodule.span ℝ (Set.range x) = ⊤) :
    (∀ Z, Vf x Z ↔ Vf (hom v) Z) ∧ finrank ℝ E = d + 1 ∧ ∀ f : Dual ℝ E, (∀ i, 0 ≤ f (x i)) → ∃ c : Fac v → ℝ, (∀ Z, 0 ≤ c Z) ∧ f = ∑ Z, c Z • φ Z := by
  have P : Pat (hom v) (fun Z : Fac v => Z.1) x φ := ⟨h0, h1, fun Z => (isFace_vf v Z.1).1 Z.2.1, fac_sep v, vf_empty v, hs, by rw [rk_univ hv]; exact hE⟩
  refine ⟨P.faces, ?_, fun f hf => P.cone _ ∅ rfl P.empty f (fun i hi => absurd hi (Set.notMem_empty i)) fun _ _ _ _ i _ => hf i⟩
  have := P.rank_eq (vf_univ _)
  rw [rk_univ hv] at this
  rw [← this]; unfold rk; rw [Set.image_univ, hs, finrank_top]

end cone

end PT4.Fd

end
