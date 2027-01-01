/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Caps.CountCore
public import Library.Caps.Defs
public import Library.DimSix.Main
public import Library.Caps.Level
public import Library.Caps.Combinatorics
public import Library.Caps.Kernel
public import Library.Caps.Planes
public import Library.Caps.Centre
public import Library.Caps.Polygon
public import Library.Caps.Levels
public import Library.Caps.Glue
public import Library.CapsFour.Defs
public import Library.CapsFour.Rigid
public import Library.CapsFour.Few

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. w is a family of points w_k in R^d with an index set K. A subset Z of K is a face of w if there are a real b and a vector a in R^d with b + a.w_k >= 0 for all k in K and Z = {k : b + a.w_k = 0}. This includes the empty set and the full set. An isomorphism from v (index set I) to w (index set K) is a bijection s : I -> K such that a subset Z of I is a face of v if and only if s(Z) is a face of w. An index a is an apex of w if, for all subsets Z and Z' of K that have the same elements different from a, Z is a face if and only if Z' is (the definition states one implication for all pairs Z, Z', so it gives both). For a pyramid the top is an apex in this sense.

apex_map. Let s be an isomorphism from v to w and a an apex of v. Let Z and Z' be subsets of K that have the same elements different from s(a), and let Z be a face of w. Then the preimages of Z and Z' under s have the same elements different from a, and the preimage of Z is a face of v. So the preimage of Z' is a face of v, and Z' is a face of w.

apex_swap. Let a and b be apexes of w, let Z be a face, and let t be the exchange of a and b. As a is an apex, Z minus {a} is a face. The set t(Z) minus {a} has the same elements different from b as Z minus {a}: neither contains a, and an index different from a and b is in t(Z) exactly if it is in Z. As b is an apex, t(Z) minus {a} is a face. As a is an apex, t(Z) is a face.

The file also defines Many(c,d): for every eps > 0 there is N0 such that for every N >= N0 there are K >= N^((c - eps)*N) projectively unique d-polytopes, each with the vertex index set {0, ..., N-1}, pairwise not combinatorially equivalent. No statement about it is proved in this file.

=== STATEMENTS
* apex_map : Let v be a family of points in R^d with index set I and w a family of points in R^d with index set K (the same d), let s : I -> K be a bijection such that for every subset Z of I, Z is a face of v if and only if s(Z) is a face of w. If a is an apex of v, then s(a) is an apex of w. Here a is an apex if for all subsets Z, Z' of the index set that agree on all indices different from a: if Z is a face, then Z' is a face.
  Reader verdict: FAITHFUL
* apex_swap : Let w be a family of points in R^d with an index set K with decidable equality, let a and b be apexes of w, and let Z be a face of w. Then the image of Z under the exchange of a and b is a face of w. The case a = b is included.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4.Cap.Pyr

open PU6

section

variable {N d : ℕ}

/-! ## 3. Combinatorial types of pyramids -/
/-- the vertex a can be put in or out of each face -/
def Apex {κ : Type} {d : ℕ} (w : κ → Fin d → ℝ) (a : κ) : Prop := ∀ Z Z' : Set κ, (∀ j, j ≠ a → (j ∈ Z ↔ j ∈ Z')) → IsFace w Z → IsFace w Z'

theorem apex_map {ι κ : Type} {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} {σ : ι ≃ κ} (hσ : IsCombIso v w σ) {a : ι} (h : Apex v a) : Apex w (σ a) := by
  intro Z Z' hZ h1
  have e : ∀ Y : Set κ, σ '' (σ ⁻¹' Y) = Y := fun Y => Set.image_preimage_eq Y σ.surjective
  rw [← e Z, ← hσ] at h1
  rw [← e Z', ← hσ]
  exact h _ _ (fun j hj => hZ (σ j) fun h => hj (σ.injective h)) h1

/-- the exchange of two apexes carries faces to faces -/
theorem apex_swap {κ : Type} [DecidableEq κ] {d : ℕ} {w : κ → Fin d → ℝ} {a b : κ} (ha : Apex w a) (hb : Apex w b) (Z : Set κ) (h : IsFace w Z) : IsFace w (Equiv.swap a b '' Z) := by
  have h1 : IsFace w (Z \ {a}) := ha _ _ (fun j hj => by simp [hj]) h
  have h2 : IsFace w ((Equiv.swap a b '' Z) \ {a}) := by
    refine hb _ _ (fun j hj => ?_) h1
    by_cases hja : j = a
    · simp [hja]
    · have e : j ∈ Equiv.swap a b '' Z ↔ j ∈ Z := by
        rw [Equiv.image_eq_preimage_symm, Set.mem_preimage, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hja hj]
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, hja, e]
  exact ha _ _ (fun j hj => by simp [hj]) h2

end

/-- at least N^((c-ε)N) projectively unique d-polytopes with N vertices, pairwise not combinatorially equivalent, for each ε > 0 and all large N -/
def Many (c : ℝ) (d : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ ((c - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ t t', t ≠ t' → ¬ CombEquiv (v t) (v t')

end PT4.Cap.Pyr
