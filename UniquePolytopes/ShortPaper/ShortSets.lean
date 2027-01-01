/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.AsPrinted

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Proposition A.6(a) of the short paper: the list of 28 further functions
-/

namespace UniquePolytopes.ShortPaper

open UniquePolytopes.AsPrinted.Section14

/-- the 28 functions of the short table: the first 28 of the 119 functions of the long table -/
def add28 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := add25.take 28

theorem fn_inj : Function.Injective fn := by
  rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_inj] at h0 h1 h2 h3 h4
  subst_vars; rfl

/-- **Proposition A.6(a) of the short paper (prop:sets, part (a)).** Let `m = n = 25`. The set `𝓚_25` of the 45 centres `(a, b(a))` of the first row of the table is admissible. It has 105 basic functions. The 28 functions of the table are extreme for `𝓚_25`.
No two of these 133 functions are proportional.
HAND PROOF. This is Proposition 14.5(a) of the long paper (`prop_14_5_a`) with 28 of its 119 further functions. "Extreme for `𝓚`" and "admissible" depend on the set `𝓚` of centres only, and a subset of a set without proportional pairs has none. The number: the long list has 119 entries, and with the 105 basic
functions it gives 224 = 105 + 119 different functions. So no further function is a basic function, and the 28 entries of the short list, which are different, give 105 + 28 = 133 functions.
FIDELITY. The printed statement; the number 133 is that of the different functions. `add28` is the list of the first 28 entries of the long table. That the printed short table is this list was compared by a program in the check of the draft; it is not a part of this theorem. -/
theorem prop_sets_a : Admissible 25 25 (centresOf row25) ∧ (centresOf row25).card = 45 ∧ (basic 25 25 (centresOf row25)).ncard = 105 ∧
    add28.length = 28 ∧ (∀ f ∈ add28, Extreme 25 25 (centresOf row25) (fn f)) ∧
    (basic 25 25 (centresOf row25) ∪ fn '' {f | f ∈ add28}).ncard = 133 ∧ NoTwoProportional (basic 25 25 (centresOf row25) ∪ fn '' {f | f ∈ add28}) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := prop_14_5_a
  have hs : ∀ f ∈ add28, f ∈ add25 := fun f hf => List.mem_of_mem_take hf
  have hsub : fn '' {f | f ∈ add28} ⊆ fn '' {f | f ∈ add25} := Set.image_mono hs
  have hl : ∀ l : List (ℤ × ℤ × ℤ × ℤ × ℤ), {f | f ∈ l} = (l.toFinset : Set (ℤ × ℤ × ℤ × ℤ × ℤ)) := fun l => by ext f; simp
  have hB : (basic 25 25 (centresOf row25)).Finite := Set.finite_of_ncard_ne_zero (by rw [h3]; norm_num)
  have hA : ∀ l : List (ℤ × ℤ × ℤ × ℤ × ℤ), (fn '' {f | f ∈ l}).Finite := fun l => by rw [hl]; exact (Finset.finite_toSet _).image _
  have cA : ∀ l : List (ℤ × ℤ × ℤ × ℤ × ℤ), (fn '' {f | f ∈ l}).ncard = l.toFinset.card := fun l => by rw [Set.ncard_image_of_injective _ fn_inj, hl, Set.ncard_coe_finset]
  have hle : (fn '' {f | f ∈ add25}).ncard ≤ 119 := by rw [cA, ← h4]; exact List.toFinset_card_le _
  have hun := Set.ncard_union_add_ncard_inter (basic 25 25 (centresOf row25)) (fn '' {f | f ∈ add25}) hB (hA _)
  have h0 : (basic 25 25 (centresOf row25) ∩ fn '' {f | f ∈ add25}).ncard = 0 := by omega
  have hdis : Disjoint (basic 25 25 (centresOf row25)) (fn '' {f | f ∈ add28}) := by
    rw [Set.ncard_eq_zero (hB.inter_of_left _)] at h0
    exact (Set.disjoint_iff_inter_eq_empty.mpr h0).mono_right hsub
  have h28 : add28.toFinset.card = 28 := by decide +kernel
  refine ⟨h1, h2, h3, by decide +kernel, fun f hf => h5 f (hs f hf), ?_, fun F hF G hG => h7 F (Set.union_subset_union_right _ hsub hF) G (Set.union_subset_union_right _ hsub hG)⟩
  rw [Set.ncard_union_eq hdis hB (hA _), h3, cA, h28]

end UniquePolytopes.ShortPaper
