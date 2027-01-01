/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.SmallestFamilyMember

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# P(1,1) is the smallest polytope P(a,b) with a, b ≥ 1, as a statement about polytopes
-/

namespace UniquePolytopes.Strength

open PL.U3 UniquePolytopes.Challenge

/-- **The listed points are the vertices.** If the points `v i` are in convex position and there are finitely many of them, then
the extreme points of their convex hull are exactly the points `v i`.

HAND PROOF. Let `E` be the set of extreme points of `C = conv {v i}`. Then `E` is a subset of `{v i}`, so it is finite and `conv E`
is compact. By the Krein–Milman theorem `C` is the closure of `conv E`, so `C = conv E`. Suppose that `v i` is not in `E`. Then `E`
is a subset of `{v j} \ {v i}`, so `v i` lies in the convex hull of the other points. This contradicts convex position.

FIDELITY. A helper for the theorem below; it is not a printed statement. -/
theorem vertices_of_convexIndependent {ι : Type} [Finite ι] {d : ℕ} {v : ι → Fin d → ℝ} (h : ConvexIndependent ℝ v) :
    (convexHull ℝ (Set.range v)).extremePoints ℝ = Set.range v := by
  have hsub : (convexHull ℝ (Set.range v)).extremePoints ℝ ⊆ Set.range v := extremePoints_convexHull_subset
  refine Set.Subset.antisymm hsub ?_
  have hfin : ((convexHull ℝ (Set.range v)).extremePoints ℝ).Finite := (Set.finite_range v).subset hsub
  have hKM := closure_convexHull_extremePoints ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ (Set.range v))
  rw [(hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at hKM
  rintro x ⟨i, rfl⟩
  by_contra hx
  have hmem : v i ∈ convexHull ℝ ((convexHull ℝ (Set.range v)).extremePoints ℝ) := by
    rw [hKM]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
  refine (convexIndependent_set_iff_notMem_convexHull_sdiff.1 h.range) (v i) ⟨i, rfl⟩ (convexHull_mono ?_ hmem)
  exact fun y hy => ⟨hsub hy, fun hyi => hx (Set.mem_singleton_iff.1 hyi ▸ hy)⟩

/-- **`P(1,1)` is the smallest polytope to which parts (d) and (e) of Proposition 12.8 apply, with 1393 vertices.**

PRINTED (the text after the proof of Proposition 12.8): "The smallest polytope to which (d) and (e) apply is $P(1,1)$, with
$1393$ vertices; see Corollary 12.11. It has only one realization up to projective maps". Parts (d) and (e) are printed for:
"Let $P=P(a,b)$ with $a,b\ge1$."

HAND PROOF. By Proposition 12.6 (`prop_acnunique`) a family of points `P(a,b)` exists for all `a, b`, and each one is a polytope
(its points are in convex position and span `ℝ^4` affinely) and is projectively unique. By Proposition 12.7 it has
`f0 = 6ab + 102a + 84b + 1201` listed points. Because the points are in convex position, they are pairwise different and they are
exactly the extreme points of the convex hull (`vertices_of_convexIndependent`), so `f0` is the number of vertices of the polytope.
For `a, b ≥ 1` we have `ab ≥ 1`, so `f0 ≥ 6 + 102 + 84 + 1201 = 1393`; if `a ≥ 2` or `b ≥ 2`, then `102a + 84b > 186`, so
`f0 > 1393`.

FIDELITY. Differences from the print:
(1) "The polytope P(a,b)" is read as: each family of points `P` made as in the paper (`IsPab a b P`); the statement holds for each
such family, and one exists for all `a, b`.
(2) "Smallest" is read as: the least number of vertices. The number of vertices is stated as the number of extreme points of the
convex hull, and it equals `f0 P`.
(3) "To which (d) and (e) apply" is read as the printed range of those parts, `P(a,b)` with `a, b ≥ 1`. The assertions of (d) and
(e) are not restated here, and no claim is made about other polytopes (for example about `P(a,b)` with `a = 0` or `b = 0`, or about
polytopes that are not of the form `P(a,b)`).
(4) "Only one realization up to projective maps" is `ProjectivelyUnique`, the labelled form; Lean states it for each `P(a,b)` with
`a, b ≥ 1`, not only for `P(1,1)`. Lean also adds that 1393 is reached only for `a = b = 1`. No hypothesis, no cited theorem. -/
theorem smallest_family_member_polytope :
    (∀ a b : ℕ, ∃ P : NmP a b → Fin 4 → ℝ, IsPab a b P) ∧
    (∀ P : NmP 1 1 → Fin 4 → ℝ, IsPab 1 1 P → IsPolytope P ∧ ProjectivelyUnique P ∧
      ((convexHull ℝ (Set.range P)).extremePoints ℝ).ncard = 1393 ∧ f0 P = 1393) ∧
    ∀ (a b : ℕ) (P : NmP a b → Fin 4 → ℝ), 1 ≤ a → 1 ≤ b → IsPab a b P →
      IsPolytope P ∧ ProjectivelyUnique P ∧ Function.Injective P ∧
      (convexHull ℝ (Set.range P)).extremePoints ℝ = Set.range P ∧
      ((convexHull ℝ (Set.range P)).extremePoints ℝ).ncard = f0 P ∧
      1393 ≤ ((convexHull ℝ (Set.range P)).extremePoints ℝ).ncard ∧
      (((convexHull ℝ (Set.range P)).extremePoints ℝ).ncard = 1393 → a = 1 ∧ b = 1) := by
  have key : ∀ (a b : ℕ) (P : NmP a b → Fin 4 → ℝ), IsPab a b P →
      IsPolytope P ∧ ProjectivelyUnique P ∧ Function.Injective P ∧
      (convexHull ℝ (Set.range P)).extremePoints ℝ = Set.range P ∧
      ((convexHull ℝ (Set.range P)).extremePoints ℝ).ncard = f0 P := by
    intro a b P hP
    have h1 := (pab_numbers a b hP).1
    have : Finite (NmP a b) := Nat.finite_of_card_ne_zero (by rw [(prop_acncount a b hP).1.1]; omega)
    have hE := vertices_of_convexIndependent h1.2
    refine ⟨h1, (pab_unique a b hP).1, h1.2.injective, hE, ?_⟩
    rw [hE]; exact Set.ncard_range_of_injective h1.2.injective
  refine ⟨fun a b => (prop_acnunique a b).1, fun P hP => ?_, fun a b P ha hb hP => ?_⟩
  · obtain ⟨h1, h2, -, -, h5⟩ := key 1 1 P hP
    have h6 := smallest_family_member.2.1 P hP
    exact ⟨h1, h2, h5.trans h6, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := key a b P hP
    have h6 := smallest_family_member.2.2 a b P ha hb hP
    refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
    · rw [h5]; exact h6.1
    · rw [h5]; exact h6.2

end UniquePolytopes.Strength
