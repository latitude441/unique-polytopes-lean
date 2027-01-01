/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.Lattice
public import Library.Classes.Uniqueness

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

SEVERAL SYSTEMS ON ONE VERTEX SET. Let (X s, C s), s in an index set, be systems `Sys0` with the same numbers N1, M1, the same number c of further columns, the same signs of all caps at all cells, and with the condition on neighbouring holes (`Grid`). Let each planar solution of the cap conditions of one system be the column list of one of the systems. Then the polytopes `Qc` of the systems have one vertex set, the identity is an isomorphism of all their face lattices, every realization of this lattice is projectively equivalent (with the names) to one of them, and two of them are projectively equivalent with the names only if their columns agree.
Faces: an affine function on the vertices of `pol` is a linear form on the vectors in R^5 divided by the positive number `hgt` (`face_iff`), so the lattice lemma gives the isomorphism (`comb`). Realizations: `first` gives planar columns a with the integer columns fixed; by hypothesis they are the columns of the system s'; cells and incidences of s and s' agree, so `finish` applies to s' (`realize`). Different models: a projective equivalence with the names gives a linear map Phi of R^5 with Phi(v_i) = l_i v'_i, l_i > 0. The sides of the rows 0,1,2,3 are the same vectors u_0,..,u_3 in both models, u_3 - 3u_2 + 3u_1 - u_0 = 0 and u_0, u_1, u_2 are independent, so l is one number mu on them and Phi e_0 = mu e_0. In the same way for the sides of the columns 0,..,3, with the same mu because of e_0. So Phi = mu on the space of the column sides, and the side of the columns t, t+1 is the same vector in both models: the sums x_t + x_(t+1) agree, and x_0 = 0.

Notes on the statements. The conclusions are stated with `PU6.IsPolytope`, `PU6.IsCombIso`, `PU6.IsProjIso`, always with the names (the bijection is the identity of the common vertex set). `VV` is the vertex set: columns, rows, caps.

=== STATEMENTS
* Qc, comb, realize : Several systems on one vertex set.
* face_iff : The faces are the zero sets of the linear forms that are ≥ 0 on the vectors
* col_core : The vectors of the first sides determine a linear map up to one factor on the space of the column sides
* chart_c : The chart of a model on the common vertex set
-/

/-! # Classes: model

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith

namespace PT4.Cls

/-! ## 1. The common vertex set -/
/-- the common vertex set: numbers of columns, numbers of rows, caps -/
abbrev VV (ι : Type) (N1 M1 c : ℕ) : Type := ZMod (N1 + c + 100 + 1) ⊕ ZMod (mm M1) ⊕ (ι ⊕ {d : Ix0 // d.Ok N1 M1 c})

/-- all caps of a system -/
noncomputable def EE {ι : Type} (N1 M1 c : ℕ) (X : Finset ℝ) (C : ι → Ell) : ι ⊕ {d : Ix0 // d.Ok N1 M1 c} → Ell
  | .inl i => C i
  | .inr d => cap0 N1 M1 X d.1

/-- the polytope of a system, on the common vertex set -/
noncomputable def Qc {ι : Type} (N1 M1 c : ℕ) (X : Finset ℝ) (C : ι → Ell) (h : X.card = c) : VV ι N1 M1 c → Fin 4 → ℝ := by
  subst h; exact pol N1 M1 X C

/-- the vectors in R^5 -/
noncomputable abbrev gv {ι : Type} (N1 M1 c : ℕ) (X : Finset ℝ) (C : ι → Ell) : VV ι N1 M1 c → Fin 5 → ℝ :=
  gvec (N1 + c + 100 + 1) (mm M1) (col N1 X) (fun k => (k : ℝ)) (EE N1 M1 c X C)

/-- valid cells -/
def okc {ι : Type} (N1 M1 c : ℕ) (X : Finset ℝ) (C : ι → Ell) (t : ZMod (N1 + c + 100 + 1)) (r : ZMod (mm M1)) : Prop :=
  ∀ κ, 0 ≤ (EE N1 M1 c X C κ).F (col N1 X t.val) (r.val : ℝ)

/-- vertices of the facet of a cell -/
def Incc {ι : Type} (N1 M1 c : ℕ) (X : Finset ℝ) (C : ι → Ell) (t : ZMod (N1 + c + 100 + 1)) (r : ZMod (mm M1)) : VV ι N1 M1 c → Prop
  | .inl i => t = i ∨ t = i + 1
  | .inr (.inl j) => r = j ∨ r = j + 1
  | .inr (.inr κ) => (EE N1 M1 c X C κ).F (col N1 X t.val) (r.val : ℝ) = 0

section

variable {ι : Type} {N1 M1 c : ℕ} {X X' : Finset ℝ} {C C' : ι → Ell}

theorem EE_cap (κ : Kap ι N1 M1 X) : EE N1 M1 X.card X C κ = cap N1 M1 X C κ := by rcases κ with i | d <;> rfl

theorem gv_vec (v : Vtx ι N1 M1 X) : gv N1 M1 X.card X C v = vec N1 M1 X C v := by
  rcases v with t | r | κ
  · rfl
  · rfl
  · show (EE N1 M1 X.card X C κ).vec = (cap N1 M1 X C κ).vec
    rw [EE_cap]

instance fin_ix (N1 M1 c : ℕ) : Finite {d : Ix0 // d.Ok N1 M1 c} := by
  obtain ⟨X, hX⟩ : ∃ X : Finset ℝ, X.card = c := ⟨(Finset.range c).image (fun k : ℕ => (k : ℝ)), by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]⟩
  subst hX
  infer_instance

theorem poly_c [Finite ι] (hA : Sys0 N1 M1 X C) (h : X.card = c) : PU6.IsPolytope (Qc N1 M1 c X C h) := by
  subst h
  exact (exist hA).poly

/-- the faces are the zero sets of the linear forms that are ≥ 0 on the vectors -/
theorem face_iff (hA : Sys0 N1 M1 X C) (h : X.card = c) (Z : Set (VV ι N1 M1 c)) :
    PU6.IsFace (Qc N1 M1 c X C h) Z ↔ ∃ φ : Dual ℝ (Fin 5 → ℝ), (∀ v, 0 ≤ φ (gv N1 M1 c X C v)) ∧ Z = {v | φ (gv N1 M1 c X C v) = 0} := by
  subst h
  have hp := vec_pos hA
  constructor
  · rintro ⟨b, a, h1, h2⟩
    have key : ∀ v : Vtx ι N1 M1 X, (b • hL N1 M1 X C + ∑ k : Fin 4, a k • (LinearMap.proj k.succ : (Fin 5 → ℝ) →ₗ[ℝ] ℝ)) (gv N1 M1 X.card X C v)
        = hgt N1 M1 X C (vec N1 M1 X C v) * (b + ∑ k, a k * pol N1 M1 X C v k) := by
      intro v
      rw [gv_vec]
      have e : ∀ k : Fin 4, vec N1 M1 X C v k.succ = hgt N1 M1 X C (vec N1 M1 X C v) * pol N1 M1 X C v k := by
        intro k; unfold pol; rw [mul_div_cancel₀ _ (hp v).ne']
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul, hL_apply]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by rw [e k]; ring
    refine ⟨b • hL N1 M1 X C + ∑ k : Fin 4, a k • (LinearMap.proj k.succ : (Fin 5 → ℝ) →ₗ[ℝ] ℝ), fun v => ?_, ?_⟩
    · rw [key]; exact mul_nonneg (hp v).le (h1 v)
    · rw [h2]
      ext v
      show _ = 0 ↔ _ = 0
      rw [key, mul_eq_zero]
      exact ⟨Or.inr, fun k => k.resolve_left (hp v).ne'⟩
  · rintro ⟨φ, h1, h2⟩
    obtain ⟨b, a, hb⟩ := chart_form hA φ
    have key : ∀ v : Vtx ι N1 M1 X, φ (gv N1 M1 X.card X C v) = hgt N1 M1 X C (vec N1 M1 X C v) * (b + ∑ k, a k * pol N1 M1 X C v k) := by
      intro v; rw [gv_vec]; exact hb v
    refine ⟨b, a, fun v => ?_, ?_⟩
    · have k := h1 v
      rw [key] at k
      exact (mul_nonneg_iff_of_pos_left (hp v)).1 k
    · rw [h2]
      ext v
      show _ = 0 ↔ _ = 0
      rw [key, mul_eq_zero]
      exact ⟨fun k => k.resolve_left (hp v).ne', Or.inr⟩

theorem Same.symm {κ : Type} {n m : ℕ} {f g f' g' : ℕ → ℝ} {E E' : κ → Ell} (S : Same n m f g f' g' E E') : Same n m f' g' f g E' E :=
  fun c t r a b => ⟨(S c t r a b).1.symm, (S c t r a b).2.symm⟩

/-- the identity is an isomorphism of the face lattices -/
theorem comb [Finite ι] (hA : Sys0 N1 M1 X C) (hA' : Sys0 N1 M1 X' C') (h : X.card = c) (h' : X'.card = c)
    (G : Grid (N1 + c + 100 + 1) (mm M1) (col N1 X) (fun k => (k : ℝ)) (EE N1 M1 c X C)) (G' : Grid (N1 + c + 100 + 1) (mm M1) (col N1 X') (fun k => (k : ℝ)) (EE N1 M1 c X' C'))
    (S : Same (N1 + c + 100 + 1) (mm M1) (col N1 X) (fun k => (k : ℝ)) (col N1 X') (fun k => (k : ℝ)) (EE N1 M1 c X C) (EE N1 M1 c X' C')) :
    PU6.IsCombIso (Qc N1 M1 c X C h) (Qc N1 M1 c X' C' h') (Equiv.refl _) := by
  intro Z
  rw [Equiv.coe_refl, Set.image_id, face_iff hA h, face_iff hA' h']
  constructor
  · rintro ⟨φ, h1, h2⟩
    obtain ⟨φ', k1, k2⟩ := lattice G G' S φ h1
    exact ⟨φ', k1, by rw [h2]; ext v; exact (k2 v).symm⟩
  · rintro ⟨φ, h1, h2⟩
    obtain ⟨φ', k1, k2⟩ := lattice G' G S.symm φ h1
    exact ⟨φ', k1, by rw [h2]; ext v; exact (k2 v).symm⟩

/-! ## 2. The realizations -/
theorem first_c [Finite ι] (hA : Sys0 N1 M1 X C) (h : X.card = c) (R : (ZMod (N1 + c + 100 + 1) → ℝ × ℝ) → Prop)
    (rg : ∀ a : ZMod (N1 + c + 100 + 1) → ℝ × ℝ, Poly a → (∀ t, ∀ k : ℕ, col N1 X t.val = k → a t = pt (k : ℝ)) →
      (∀ i : ι, ∃ f g : Fin 3 → ℝ, ∀ t r, okc N1 M1 c X C t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
        (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (C i).F (col N1 X t.val) (r.val : ℝ) = 0)) → R a)
    {κ : Type} [Fintype κ] (w : κ → Fin 4 → ℝ) (σ : VV ι N1 M1 c ≃ κ) (hσ : PU6.IsCombIso (Qc N1 M1 c X C h) w σ) :
    ∃ (F : ZMod (N1 + c + 100 + 1) → ZMod (mm M1) → Dual ℝ (ℝ × (Fin 4 → ℝ))) (a₀ : ZMod (N1 + c + 100 + 1) → ℝ × ℝ) (Ψ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)), R a₀ ∧
      (∀ t r, okc N1 M1 c X C t r → ∀ i, 0 ≤ F t r ((1 : ℝ), w (σ i)) ∧ (F t r ((1 : ℝ), w (σ i)) = 0 ↔ Incc N1 M1 c X C t r i)) ∧
      ∀ t r, okc N1 M1 c X C t r → ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * T (a₀ t) (pt (r.val : ℝ)) (Ψ x) := by
  subst h
  have o : ∀ t r, okc N1 M1 X.card X C t r ↔ ok N1 M1 X C t r := fun t r => forall_congr' fun κ => by rw [EE_cap]; exact Iff.rfl
  have ic : ∀ t r i, Incc N1 M1 X.card X C t r i ↔ Inc N1 M1 X C t r i := by
    rintro t r (i | j | κ)
    · exact Iff.rfl
    · exact Iff.rfl
    · show (EE N1 M1 X.card X C κ).F _ _ = 0 ↔ _
      rw [EE_cap]; exact Iff.rfl
  obtain ⟨F, a₀, Ψ, h1, h2, h3⟩ := first (layout0 hA) (exist hA) (fun k x hx e => (hA.hX x hx).2.2 k (by exact_mod_cast e)) R
    (fun a pa ha hc => rg a pa ha (fun i => by obtain ⟨f, g, k⟩ := hc i; exact ⟨f, g, fun t r hh => k t r ((o t r).1 hh)⟩)) w σ hσ
  exact ⟨F, a₀, Ψ, h1, fun t r hh i => by rw [ic]; exact h2 t r ((o t r).1 hh) i, fun t r hh => h3 t r ((o t r).1 hh)⟩

theorem finish_c [Finite ι] (hA : Sys0 N1 M1 X C) (h : X.card = c) {κ : Type} (w : κ → Fin 4 → ℝ) (σ : VV ι N1 M1 c ≃ κ)
    (F : ZMod (N1 + c + 100 + 1) → ZMod (mm M1) → Dual ℝ (ℝ × (Fin 4 → ℝ))) (Ψ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ))
    (h2 : ∀ t r, okc N1 M1 c X C t r → ∀ i, 0 ≤ F t r ((1 : ℝ), w (σ i)) ∧ (F t r ((1 : ℝ), w (σ i)) = 0 ↔ Incc N1 M1 c X C t r i))
    (h3 : ∀ t r, okc N1 M1 c X C t r → ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * T (pt (col N1 X t.val)) (pt (r.val : ℝ)) (Ψ x)) :
    PU6.IsProjIso (Qc N1 M1 c X C h) w σ := by
  subst h
  have o : ∀ t r, okc N1 M1 X.card X C t r ↔ ok N1 M1 X C t r := fun t r => forall_congr' fun κ => by rw [EE_cap]; exact Iff.rfl
  have ic : ∀ t r i, Incc N1 M1 X.card X C t r i ↔ Inc N1 M1 X C t r i := by
    rintro t r (i | j | κ)
    · exact Iff.rfl
    · exact Iff.rfl
    · show (EE N1 M1 X.card X C κ).F _ _ = 0 ↔ _
      rw [EE_cap]; exact Iff.rfl
  exact finish (layout0 hA) (exist hA) w σ F Ψ (fun t r hh i => by rw [← ic]; exact h2 t r ((o t r).2 hh) i) (fun t r hh => h3 t r ((o t r).2 hh))

theorem okc_same (S : Same (N1 + c + 100 + 1) (mm M1) (col N1 X) (fun k => (k : ℝ)) (col N1 X') (fun k => (k : ℝ)) (EE N1 M1 c X C) (EE N1 M1 c X' C')) (t : ZMod (N1 + c + 100 + 1)) (r : ZMod (mm M1)) :
    okc N1 M1 c X C t r ↔ okc N1 M1 c X' C' t r :=
  forall_congr' fun κ => by rw [← not_lt, ← not_lt]; exact not_congr (S κ t.val r.val (ZMod.val_lt t) (ZMod.val_lt r)).1

theorem incc_same (S : Same (N1 + c + 100 + 1) (mm M1) (col N1 X) (fun k => (k : ℝ)) (col N1 X') (fun k => (k : ℝ)) (EE N1 M1 c X C) (EE N1 M1 c X' C')) (t : ZMod (N1 + c + 100 + 1)) (r : ZMod (mm M1))
    (i : VV ι N1 M1 c) : Incc N1 M1 c X C t r i ↔ Incc N1 M1 c X' C' t r i := by
  rcases i with i | j | κ
  · exact Iff.rfl
  · exact Iff.rfl
  · exact (S κ t.val r.val (ZMod.val_lt t) (ZMod.val_lt r)).2

/-- EVERY REALIZATION IS ONE OF THE MODELS -/
theorem realize [Finite ι] {J : Type} (X : J → Finset ℝ) (C : J → ι → Ell) (sys : ∀ s, Sys0 N1 M1 (X s) (C s)) (hc : ∀ s, (X s).card = c)
    (S : ∀ s s', Same (N1 + c + 100 + 1) (mm M1) (col N1 (X s)) (fun k => (k : ℝ)) (col N1 (X s')) (fun k => (k : ℝ)) (EE N1 M1 c (X s) (C s)) (EE N1 M1 c (X s') (C s'))) (s : J)
    (rg : ∀ a : ZMod (N1 + c + 100 + 1) → ℝ × ℝ, Poly a → (∀ t, ∀ k : ℕ, col N1 (X s) t.val = k → a t = pt (k : ℝ)) →
      (∀ i : ι, ∃ f g : Fin 3 → ℝ, ∀ t r, okc N1 M1 c (X s) (C s) t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
        (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (C s i).F (col N1 (X s) t.val) (r.val : ℝ) = 0)) → ∃ s', ∀ t, a t = pt (col N1 (X s') t.val))
    {κ : Type} [Fintype κ] (w : κ → Fin 4 → ℝ) (σ : VV ι N1 M1 c ≃ κ) (hσ : PU6.IsCombIso (Qc N1 M1 c (X s) (C s) (hc s)) w σ) :
    ∃ s', PU6.IsProjIso (Qc N1 M1 c (X s') (C s') (hc s')) w σ := by
  obtain ⟨F, a₀, Ψ, ⟨s', hs'⟩, h2, h3⟩ := first_c (sys s) (hc s) (fun a => ∃ s', ∀ t, a t = pt (col N1 (X s') t.val)) rg w σ hσ
  refine ⟨s', finish_c (sys s') (hc s') w σ F Ψ (fun t r o i => ?_) (fun t r o => ?_)⟩
  · rw [incc_same (S s' s)]
    exact h2 t r ((okc_same (S s' s) t r).1 o) i
  · obtain ⟨k, hk, e⟩ := h3 t r ((okc_same (S s' s) t r).1 o)
    exact ⟨k, hk, fun x => by rw [e, hs' t]⟩

/-! ## 3. Two different models are not equivalent -/
/-- the side r, r+1 of the integer rows -/
def uu (r : ℝ) : Fin 5 → ℝ := ![r * (r + 1), 0, 0, -(r + (r + 1)), 1]

/-- the side t, t+1 of the integer columns -/
def vv (t : ℝ) : Fin 5 → ℝ := ![t * (t + 1), -(t + (t + 1)), 1, 0, 0]

theorem uu3 : uu ((3 : ℕ) : ℝ) - (3 : ℝ) • uu ((2 : ℕ) : ℝ) + (3 : ℝ) • uu ((1 : ℕ) : ℝ) - uu ((0 : ℕ) : ℝ) = 0 := by
  ext i; fin_cases i <;> simp [uu] <;> norm_num

theorem vv3 : vv ((3 : ℕ) : ℝ) - (3 : ℝ) • vv ((2 : ℕ) : ℝ) + (3 : ℝ) • vv ((1 : ℕ) : ℝ) - vv ((0 : ℕ) : ℝ) = 0 := by
  ext i; fin_cases i <;> simp [vv] <;> norm_num

theorem uu2 : uu ((2 : ℕ) : ℝ) - (2 : ℝ) • uu ((1 : ℕ) : ℝ) + uu ((0 : ℕ) : ℝ) = ![2, 0, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [uu] <;> norm_num

theorem vv2 : vv ((2 : ℕ) : ℝ) - (2 : ℝ) • vv ((1 : ℕ) : ℝ) + vv ((0 : ℕ) : ℝ) = ![2, 0, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [vv] <;> norm_num

theorem vv_all (p q : ℝ) : (![p, -q, 1, 0, 0] : Fin 5 → ℝ) = (1 - (q - 1) / 2) • vv ((0 : ℕ) : ℝ) + ((q - 1) / 2) • vv ((1 : ℕ) : ℝ) + (p / 2 - (q - 1) / 2) • ![2, 0, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [vv] <;> ring

/-- the vectors of the first sides determine a linear map up to one factor on the space of the column sides -/
theorem col_core {κ : Type} {n m : ℕ} (hn : 5 ≤ n) (hm : 5 ≤ m) [NeZero n] [NeZero m] {f f' : ℕ → ℝ} (h : ∀ t : ℕ, t ≤ 4 → f t = t) (h' : ∀ t : ℕ, t ≤ 4 → f' t = t) {E : κ → Ell} {E' : κ → Ell}
    (Φ : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) (l : ZMod n ⊕ ZMod m ⊕ κ → ℝ) (hl : ∀ v, 0 < l v)
    (H : ∀ v, Φ (gvec n m f (fun k => (k : ℝ)) E v) = l v • gvec n m f' (fun k => (k : ℝ)) E' v) : ∀ t, t < n → f t = f' t := by
  have vn : ∀ t : ℕ, t < n → ((t : ℕ) : ZMod n).val = t := fun t ht => ZMod.val_cast_of_lt ht
  have vm : ∀ t : ℕ, t < m → ((t : ℕ) : ZMod m).val = t := fun t ht => ZMod.val_cast_of_lt ht
  -- rows
  have U : ∀ r : ℕ, r ≤ 3 → Φ (uu (r : ℝ)) = l (.inr (.inl (r : ZMod m))) • uu (r : ℝ) := by
    intro r hr
    have e := H (.inr (.inl (r : ZMod m)))
    have g : ∀ (f : ℕ → ℝ) (E : κ → Ell), gvec n m f (fun k => (k : ℝ)) E (.inr (.inl (r : ZMod m))) = uu (r : ℝ) := by
      intro f E
      simp only [gvec, side, vm r (by omega)]
      rw [ite_eq_left (by omega)]
      push_cast
      rfl
    rw [g, g] at e; exact e
  have V : ∀ t : ℕ, t + 1 < n → Φ ![f t * f (t + 1), -(f t + f (t + 1)), 1, 0, 0] = l (.inl (t : ZMod n)) • ![f' t * f' (t + 1), -(f' t + f' (t + 1)), 1, 0, 0] := by
    intro t ht
    have e := H (.inl (t : ZMod n))
    have g : ∀ (f : ℕ → ℝ) (E : κ → Ell), gvec n m f (fun k => (k : ℝ)) E (.inl (t : ZMod n)) = ![f t * f (t + 1), -(f t + f (t + 1)), 1, 0, 0] := by
      intro f E
      simp only [gvec, side, vn t (by omega)]
      rw [ite_eq_left (by omega)]
      rfl
    rw [g, g] at e; exact e
  have V' : ∀ t : ℕ, t ≤ 3 → Φ (vv (t : ℝ)) = l (.inl (t : ZMod n)) • vv (t : ℝ) := by
    intro t ht
    have e := V t (by omega)
    rw [h t (by omega), h' t (by omega), h (t + 1) (by omega), h' (t + 1) (by omega)] at e
    push_cast at e
    exact e
  -- one factor on four vectors with third difference 0
  obtain ⟨μ, hμ, u0, u1, u2⟩ : ∃ μ : ℝ, 0 < μ ∧ Φ (uu ((0 : ℕ) : ℝ)) = μ • uu ((0 : ℕ) : ℝ) ∧ Φ (uu ((1 : ℕ) : ℝ)) = μ • uu ((1 : ℕ) : ℝ) ∧ Φ (uu ((2 : ℕ) : ℝ)) = μ • uu ((2 : ℕ) : ℝ) := by
    have a0 := U 0 (by omega); have a1 := U 1 (by omega); have a2 := U 2 (by omega); have a3 := U 3 (by omega)
    have p0 := hl (.inr (.inl ((0 : ℕ) : ZMod m)))
    generalize l (.inr (.inl ((0 : ℕ) : ZMod m))) = l0 at *
    generalize l (.inr (.inl ((1 : ℕ) : ZMod m))) = l1 at *
    generalize l (.inr (.inl ((2 : ℕ) : ZMod m))) = l2 at *
    generalize l (.inr (.inl ((3 : ℕ) : ZMod m))) = l3 at *
    have zz : l3 • uu ((3 : ℕ) : ℝ) - (3 : ℝ) • (l2 • uu ((2 : ℕ) : ℝ)) + (3 : ℝ) • (l1 • uu ((1 : ℕ) : ℝ)) - l0 • uu ((0 : ℕ) : ℝ) = 0 := by
      rw [← a0, ← a1, ← a2, ← a3, ← map_smul, ← map_smul, ← map_sub, ← map_add, ← map_sub, uu3, map_zero]
    have z0 := congrFun zz 0; have z3 := congrFun zz 3; have z4 := congrFun zz 4
    simp [uu] at z0 z3 z4
    have e1 : l1 = l0 := by linarith
    have e2 : l2 = l0 := by linarith
    exact ⟨l0, p0, a0, by rw [a1, e1], by rw [a2, e2]⟩
  obtain ⟨ν, v0, v1, v2⟩ : ∃ ν : ℝ, Φ (vv ((0 : ℕ) : ℝ)) = ν • vv ((0 : ℕ) : ℝ) ∧ Φ (vv ((1 : ℕ) : ℝ)) = ν • vv ((1 : ℕ) : ℝ) ∧ Φ (vv ((2 : ℕ) : ℝ)) = ν • vv ((2 : ℕ) : ℝ) := by
    have a0 := V' 0 (by omega); have a1 := V' 1 (by omega); have a2 := V' 2 (by omega); have a3 := V' 3 (by omega)
    generalize l (.inl ((0 : ℕ) : ZMod n)) = l0 at *
    generalize l (.inl ((1 : ℕ) : ZMod n)) = l1 at *
    generalize l (.inl ((2 : ℕ) : ZMod n)) = l2 at *
    generalize l (.inl ((3 : ℕ) : ZMod n)) = l3 at *
    have zz : l3 • vv ((3 : ℕ) : ℝ) - (3 : ℝ) • (l2 • vv ((2 : ℕ) : ℝ)) + (3 : ℝ) • (l1 • vv ((1 : ℕ) : ℝ)) - l0 • vv ((0 : ℕ) : ℝ) = 0 := by
      rw [← a0, ← a1, ← a2, ← a3, ← map_smul, ← map_smul, ← map_sub, ← map_add, ← map_sub, vv3, map_zero]
    have z0 := congrFun zz 0; have z3 := congrFun zz 1; have z4 := congrFun zz 2
    simp [vv] at z0 z3 z4
    have e1 : l1 = l0 := by linarith
    have e2 : l2 = l0 := by linarith
    exact ⟨l0, a0, by rw [a1, e1], by rw [a2, e2]⟩
  -- the common vector e_0
  have w1 : Φ ![2, 0, 0, 0, 0] = μ • ![2, 0, 0, 0, 0] := by
    rw [← uu2, map_add, map_sub, map_smul, u0, u1, u2]; module
  have w2 : Φ ![2, 0, 0, 0, 0] = ν • ![2, 0, 0, 0, 0] := by
    rw [← vv2, map_add, map_sub, map_smul, v0, v1, v2]; module
  have e : ν = μ := by
    have k := congrFun (w2.symm.trans w1) 0
    simp at k
    linarith
  subst e
  have all : ∀ p q : ℝ, Φ ![p, -q, 1, 0, 0] = ν • ![p, -q, 1, 0, 0] := by
    intro p q
    rw [vv_all p q, map_add, map_add, map_smul, map_smul, map_smul, v0, v1, w1]; module
  intro t
  induction t with
  | zero => intro _; rw [h 0 (by omega), h' 0 (by omega)]
  | succ t ih =>
    intro ht
    have i := ih (by omega)
    have k := V t ht
    rw [all] at k
    have k1 := congrFun k 1; have k2 := congrFun k 2
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero, mul_one] at k1 k2
    rw [← k2, i] at k1
    have := mul_left_cancel₀ hμ.ne' k1
    linarith

/-- the chart of a model on the common vertex set -/
theorem chart_c (hA : Sys0 N1 M1 X C) (h : X.card = c) : ∃ (θ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (ρ : VV ι N1 M1 c → ℝ),
    ∀ v, 0 < ρ v ∧ gv N1 M1 c X C v = ρ v • θ ((1 : ℝ), Qc N1 M1 c X C h v) := by
  subst h
  exact ⟨tht hA, fun v => hgt N1 M1 X C (vec N1 M1 X C v), fun v => ⟨vec_pos hA v, by rw [gv_vec]; exact tht_pol hA v⟩⟩

end

end PT4.Cls
