/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.PolytopeCones.ProjectivelyUnique

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file connects two definitions of projective uniqueness that are used for "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

Objects. A listed polytope is a family v = (v_i) of points of R^d, i in a finite set I, that spans R^d affinely and is convexly independent. A subset of I is an index face if it is the zero set of an affine function that is >= 0 at all v_i. v is projectively unique if for each listed polytope w (finite index set J) in R^d and each bijection sigma : I -> J that preserves index faces in both directions there are a linear bijection g of R x R^d and k_i > 0 with g(1, v_i) = k_i (1, w_{sigma(i)}). The second definition is for a convex set P in a normed space: any two convex hulls Q, R of finite sets in finite-dimensional normed spaces whose ordered sets of exposed faces are isomorphic to that of P are projectively equivalent. For a set Q let H(Q) be the span of the points (1, x), x in Q.

dual_coord. (t, u) = t (1, 0) + sum_k u_k (0, e_k); apply the linear form H.
lin_split. (1, x) = (1, 0) + (0, x).
mem_hull. The set of the points sum t_i v_i with t_i >= 0, sum t_i = 1 and t_i = 0 outside Z is convex and contains the v_i with i in Z, so it contains the hull. Conversely such a sum is a convex combination of points v_i with i in Z.

Faces. Each vertex is an index face: by convex independence v_i is not in the hull of the other points, so a hyperplane separates it strictly (singleton_face). The index faces are the zero sets of the linear forms on R x R^d that are >= 0 at the points (1, v_i) (isFace_iff). A form of this kind is >= 0 on the hull, and its zero set on the hull is the hull of the v_i in it, by mem_hull (hull_zero). So Z -> hull of {v_i : i in Z} is an isomorphism from the ordered set of index faces to the ordered set of exposed faces of the hull (faceIso). An isomorphism of the index faces of two listed polytopes maps the empty face to the empty face and the one-point faces to the one-point faces, so it comes from a bijection of the indices (perm_of_iso). Each polytope that spans R^d is the hull of a listed polytope, namely of its extreme points (exists_list).

bridge_unique. Let P be the hull of v, Q the hull of a finite set T in a space Y, and e an isomorphism from the faces of P to the faces of Q. A chain argument for faces gives dim H(Q) = dim H(P) = d + 1. So there is a linear map A : R x Y -> R x R^d that keeps the first coordinate and is injective on H(Q) (exists_chart). The image q(Q) in R^d is a polytope that spans R^d, with the same ordered set of faces as Q (chart_faces). Let w be the list of its extreme points. The isomorphisms of the ordered sets of faces give a bijection sigma : I -> J that preserves index faces. By the hypothesis there is a linear bijection g with g(1, v_i) = k_i (1, w_{sigma(i)}), k_i > 0. Then g^-1 o A is a linear injection on H(Q) that carries the vertices (1, x) to positive multiples of the (1, v_i). A linear map that does this for the vertices maps each (1, x), x in Q, to a positive multiple of some (1, y) with y in P, because the positive multiples of points of P form a convex cone (hull_rays). So Q is carried onto P by a projective map (realize). For two such Q and R one composes the map for Q with the inverse of the map for R (projective_between). So Q and R are projectively equivalent.

=== STATEMENTS
* dual_coord : Let d be a natural number, H a linear form on R x R^d, t real and u in R^d. Then H(t, u) = t H(1, 0) + sum over k of H(0, e_k) u_k.
  Reader verdict: FAITHFUL
* mem_hull : Let v be a family of points of R^d with a finite index set I, Z a subset of I and x in R^d. Then x is in the convex hull of {v_i : i in Z} if and only if there are real t_i, i in I, with t_i >= 0 for all i, t_i = 0 for i not in Z, sum of all t_i = 1 and sum of all t_i v_i = x.
  Reader verdict: FAITHFUL
* lin_split : Let X be a real vector space, L a linear form on R x X and x in X. Then L(1, x) = L(1, 0) + L(0, x).
  Reader verdict: FAITHFUL
* bridge_unique : Let v be a family of points of R^d with a finite index set that spans R^d affinely and is convexly independent, and let v be projectively unique as a listed polytope (each bijection of its indices with those of a listed polytope w in R^d, with a finite index set, that preserves index faces in both directions is given by a linear bijection of R x R^d that maps (1, v_i) to a positive multiple of (1, w_{sigma(i)})). Then the convex hull P of v is projectively unique in the other sense: for all finite-dimensional real normed spaces Y, Z, each Q in Y and R in Z that are convex hulls of finite sets, and all order isomorphisms from the exposed faces of P to those of Q and to those of R, the sets Q and R are projectively equivalent.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

namespace PU8

/-! ### Affine definitions -/
/-- `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d` -/
def IsPolytope {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v

/-- `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight -/
def IsFace {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}

/-- the bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions -/
def IsCombIso {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : Prop :=
  ∀ Z : Set ι, IsFace v Z ↔ IsFace w (σ '' Z)

/-- combinatorial equivalence -/
def CombEquiv {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) : Prop :=
  ∃ σ : ι ≃ κ, IsCombIso v w σ

/-- a projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the
homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i` -/
def IsProjIso {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : ι → ℝ),
    ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : ℝ × (Fin d → ℝ))

/-- a polytope is projectively unique when the projective transformations act transitively on its realizations with labelled
vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for
all `i` -/
def ProjectivelyUnique {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), IsPolytope w → ∀ σ : ι ≃ κ, IsCombIso v w σ → IsProjIso v w σ

end PU8

namespace PU8

open Module

/-- homogeneous projective uniqueness (strong form: only one direction of the face correspondence is used) -/
def HPU {ι : Type} {E : Type} [AddCommGroup E] [Module ℝ E] (x : ι → E) : Prop :=
  ∀ (E' : Type) [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E'], finrank ℝ E' = finrank ℝ E →
    ∀ x' : ι → E', (∀ H : Dual ℝ E, (∀ i, 0 ≤ H (x i)) →
      ∃ H' : Dual ℝ E', ∀ i, 0 ≤ H' (x' i) ∧ (H' (x' i) = 0 ↔ H (x i) = 0)) →
    ∃ (g : E ≃ₗ[ℝ] E') (k : ι → ℝ), ∀ i, 0 < k i ∧ x' i = k i • g (x i)

end PU8

namespace PU8

open Module

/-- homogeneous polytopes: the vectors span, lie in an open half-space, and each of them is an exposed ray -/
structure HPoly {ι : Type} {E : Type} [AddCommGroup E] [Module ℝ E] (x : ι → E) : Prop where
  span : Submodule.span ℝ (Set.range x) = ⊤
  pos : ∃ l : Dual ℝ E, ∀ i, 0 < l (x i)
  vert : ∀ i, ∃ H : Dual ℝ E, H (x i) = 0 ∧ ∀ j, j ≠ i → 0 < H (x j)

end PU8

namespace PU8

open Module

/-- a linear form on `ℝ × ℝ^d` as an affine function -/
theorem dual_coord {d : ℕ} (H : Dual ℝ (ℝ × (Fin d → ℝ))) (t : ℝ) (u : Fin d → ℝ) :
    H (t, u) = t * H (1, 0) + ∑ k, H (0, Pi.single k 1) * u k := by
  have e : ((t, u) : ℝ × (Fin d → ℝ)) = t • (1, 0) + ∑ k, u k • ((0, Pi.single k 1) : ℝ × (Fin d → ℝ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [e, map_add, map_smul, map_sum, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, smul_eq_mul]; ring

end PU8

namespace PU8.Lib

open WeightedSlack

/-- points of the hull of a subfamily -/
theorem mem_hull {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) (x : Fin d → ℝ) :
    x ∈ convexHull ℝ (v '' Z) ↔
      ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ (∀ i, i ∉ Z → t i = 0) ∧ ∑ i, t i = 1 ∧ ∑ i, t i • v i = x := by
  classical
  constructor
  · intro hx
    refine convexHull_min (t := {x | ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ (∀ i, i ∉ Z → t i = 0) ∧ ∑ i, t i = 1 ∧
      ∑ i, t i • v i = x}) ?_ ?_ hx
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, fun j hj => ?_, by simp, by simp⟩
      · dsimp only; split_ifs <;> norm_num
      · have : j ≠ i := fun h => hj (h ▸ hi)
        simp [this]
    · rintro x ⟨t, h1, h2, h3, h4⟩ y ⟨s, k1, k2, k3, k4⟩ a b ha hb hab
      refine ⟨fun i => a * t i + b * s i, fun i => ?_, fun i hi => ?_, ?_, ?_⟩
      · have := mul_nonneg ha (h1 i); have := mul_nonneg hb (k1 i); positivity
      · show a * t i + b * s i = 0
        rw [h2 i hi, k2 i hi]; ring
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, k3]; linarith
      · rw [← h4, ← k4, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [add_smul, mul_smul, mul_smul]
  · rintro ⟨t, h1, h2, h3, rfl⟩
    have e : ∑ i, t i • v i = ∑ i ∈ Finset.univ.filter (· ∈ Z), t i • v i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · rw [h2 i h, zero_smul]
    have e' : ∑ i ∈ Finset.univ.filter (· ∈ Z), t i = 1 := by
      rw [Finset.sum_filter, ← h3]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · rw [h2 i h]
    rw [e]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => h1 i) e' fun i hi => ?_
    exact subset_convexHull ℝ _ ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩

theorem lin_repr {d : ℕ} (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) (x : Fin d → ℝ) : f x = ∑ k, f (Pi.single k 1) * x k := by
  conv_lhs => rw [← LinearMap.sum_single_apply (fun _ => ℝ) x, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (Pi.single k (x k) : Fin d → ℝ) = x k • Pi.single k 1 := by
    rw [← Pi.single_smul]; simp
  rw [this, map_smul, smul_eq_mul, mul_comm]

/-- each listed point is a vertex (its singleton is a face) -/
theorem singleton_face {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ} (hv : ConvexIndependent ℝ v) (i : ι) :
    PU8.IsFace v {i} := by
  have h1 : v i ∉ convexHull ℝ (v '' {i}ᶜ) := by
    rw [hv.mem_convexHull_iff]; simp
  have hc : IsClosed (convexHull ℝ (v '' {i}ᶜ)) := (Set.toFinite _).isClosed_convexHull ℝ
  obtain ⟨f, u, h2, h3⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hc h1
  have hr : ∀ j, -f (v i) + ∑ k, f (Pi.single k 1) * v j k = f (v j) - f (v i) := fun j => by
    have := lin_repr f.toLinearMap (v j)
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [this]; ring
  have hp : ∀ j, j ≠ i → f (v i) < f (v j) := fun j hj =>
    h2.trans (h3 _ (subset_convexHull ℝ _ ⟨j, hj, rfl⟩))
  refine ⟨-f (v i), fun k => f (Pi.single k 1), fun j => ?_, ?_⟩
  · rw [hr]
    by_cases h : j = i
    · rw [h, sub_self]
    · have := hp j h; linarith
  · ext j
    show j ∈ ({i} : Set ι) ↔ -f (v i) + ∑ k, f (Pi.single k 1) * v j k = 0
    rw [hr, Set.mem_singleton_iff]
    constructor
    · rintro rfl; rw [sub_self]
    · intro h
      by_contra hj
      have := hp j hj; linarith

theorem empty_face {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : PU8.IsFace v ∅ :=
  ⟨1, 0, fun i => by simp, by ext i; simp⟩

/-- an isomorphism of the orders of index faces comes from a bijection of the vertices -/
theorem perm_of_iso {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ}
    (hv : ConvexIndependent ℝ v) (hw : ConvexIndependent ℝ w)
    (ψ : {Z : Set ι // PU8.IsFace v Z} ≃o {Z : Set κ // PU8.IsFace w Z}) :
    ∃ σ : ι ≃ κ, PU8.IsCombIso v w σ ∧ ∀ Z, (ψ Z).1 = σ '' Z.1 := by
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ}
      (hv : ConvexIndependent ℝ v) (hw : ConvexIndependent ℝ w)
      (ψ : {Z : Set ι // PU8.IsFace v Z} ≃o {Z : Set κ // PU8.IsFace w Z}) (i : ι),
      ∃ j, ψ ⟨{i}, singleton_face hv i⟩ = ⟨{j}, singleton_face hw j⟩ := by
    intro ι κ _ _ v w hv hw ψ i
    have hne : (ψ ⟨{i}, singleton_face hv i⟩).1.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have h1 : ψ ⟨{i}, singleton_face hv i⟩ ≤ ψ ⟨∅, empty_face v⟩ := by
        show (ψ ⟨{i}, singleton_face hv i⟩).1 ⊆ _
        rw [h]; exact Set.empty_subset _
      have h2 : ({i} : Set ι) ⊆ ∅ := ψ.le_iff_le.1 h1
      exact h2 rfl
    obtain ⟨j, hj⟩ := hne
    refine ⟨j, ?_⟩
    have h1 : (⟨{j}, singleton_face hw j⟩ : {Z : Set κ // PU8.IsFace w Z}) ≤ ψ ⟨{i}, singleton_face hv i⟩ := by
      show ({j} : Set κ) ⊆ _
      exact Set.singleton_subset_iff.2 hj
    have h2 : ψ.symm ⟨{j}, singleton_face hw j⟩ ≤ ⟨{i}, singleton_face hv i⟩ := by
      rw [← ψ.le_iff_le, OrderIso.apply_symm_apply]; exact h1
    have h3 : (ψ.symm ⟨{j}, singleton_face hw j⟩).1 ⊆ {i} := h2
    rcases Set.subset_singleton_iff_eq.1 h3 with h | h
    · exfalso
      have h4 : ψ.symm ⟨{j}, singleton_face hw j⟩ ≤ ⟨∅, empty_face v⟩ := by
        show (ψ.symm ⟨{j}, singleton_face hw j⟩).1 ⊆ ∅
        rw [h]
      have h5 : ψ.symm ⟨{j}, singleton_face hw j⟩ ≤ ψ.symm ⟨∅, empty_face w⟩ := by
        refine h4.trans ?_
        show (∅ : Set ι) ⊆ _
        exact Set.empty_subset _
      have h6 : ({j} : Set κ) ⊆ ∅ := ψ.symm.le_iff_le.1 h5
      exact h6 rfl
    · have : ψ.symm ⟨{j}, singleton_face hw j⟩ = ⟨{i}, singleton_face hv i⟩ := Subtype.ext h
      rw [← this, OrderIso.apply_symm_apply]
  choose s hs using key hv hw ψ
  choose r hr using key hw hv ψ.symm
  have h1 : ∀ i, r (s i) = i := fun i => by
    have := hr (s i)
    rw [← hs i, OrderIso.symm_apply_apply] at this
    exact (Set.singleton_injective (congrArg Subtype.val this)).symm
  have h2 : ∀ j, s (r j) = j := fun j => by
    have := hs (r j)
    rw [← hr j, OrderIso.apply_symm_apply] at this
    exact (Set.singleton_injective (congrArg Subtype.val this)).symm
  let σ : ι ≃ κ := ⟨s, r, h1, h2⟩
  have hmem : ∀ (Z : {Z : Set ι // PU8.IsFace v Z}) (i : ι), i ∈ Z.1 ↔ s i ∈ (ψ Z).1 := fun Z i => by
    have h3 : (⟨{i}, singleton_face hv i⟩ : {Z : Set ι // PU8.IsFace v Z}) ≤ Z ↔
        ψ ⟨{i}, singleton_face hv i⟩ ≤ ψ Z := ψ.le_iff_le.symm
    rw [hs i] at h3
    have h4 : ({i} : Set ι) ⊆ Z.1 ↔ ({s i} : Set κ) ⊆ (ψ Z).1 := h3
    rwa [Set.singleton_subset_iff, Set.singleton_subset_iff] at h4
  have himg : ∀ Z, (ψ Z).1 = σ '' Z.1 := fun Z => by
    ext j
    constructor
    · intro hj
      exact ⟨r j, (hmem Z (r j)).2 (by rw [h2]; exact hj), h2 j⟩
    · rintro ⟨i, hi, rfl⟩
      exact (hmem Z i).1 hi
  refine ⟨σ, fun Z => ⟨fun hZ => ?_, fun hZ => ?_⟩, himg⟩
  · rw [← himg ⟨Z, hZ⟩]; exact (ψ ⟨Z, hZ⟩).2
  · have h5 := himg (ψ.symm ⟨_, hZ⟩)
    rw [OrderIso.apply_symm_apply] at h5
    have h6 : Z = (ψ.symm ⟨_, hZ⟩).1 := σ.injective.image_injective h5
    rw [h6]; exact (ψ.symm ⟨_, hZ⟩).2

/-- every d-polytope is the hull of a listed polytope (its extreme points) -/
theorem exists_list {d : ℕ} {Q : Set (Fin d → ℝ)} (hQ : (∃ S : Set (Fin d → ℝ), S.Finite ∧ Q = convexHull ℝ S) ∧ affineSpan ℝ Q = ⊤) :
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin d → ℝ), PU8.IsPolytope w ∧ convexHull ℝ (Set.range w) = Q := by
  obtain ⟨⟨S, hS, rfl⟩, hspan⟩ := hQ
  have hfin : ((convexHull ℝ S).extremePoints ℝ).Finite := hS.subset extremePoints_convexHull_subset
  have hK : convexHull ℝ ((convexHull ℝ S).extremePoints ℝ) = convexHull ℝ S := by
    have h1 := closure_convexHull_extremePoints (hS.isCompact_convexHull ℝ) (convex_convexHull ℝ S)
    rwa [(hfin.isClosed_convexHull ℝ).closure_eq] at h1
  have hr : Set.range (Subtype.val : (convexHull ℝ S).extremePoints ℝ → Fin d → ℝ) = (convexHull ℝ S).extremePoints ℝ :=
    Subtype.range_coe
  refine ⟨(convexHull ℝ S).extremePoints ℝ, hfin.fintype, Subtype.val, ⟨?_, ?_⟩, ?_⟩
  · rw [hr, ← affineSpan_convexHull, hK]; exact hspan
  · exact (convex_convexHull ℝ S).convexIndependent_extremePoints
  · rw [hr]; exact hK

/-- the span of the lifted polytope is the whole space -/
theorem homSpace_top {ι : Type} {d : ℕ} {v : ι → Fin d → ℝ} (h : affineSpan ℝ (Set.range v) = ⊤) :
    HomSpace (convexHull ℝ (Set.range v)) = ⊤ := by
  set S := HomSpace (convexHull ℝ (Set.range v)) with hS
  let l : (Fin d → ℝ) →ᵃ[ℝ] ℝ × (Fin d → ℝ) :=
    (LinearMap.inr ℝ ℝ (Fin d → ℝ)).toAffineMap + AffineMap.const ℝ (Fin d → ℝ) ((1 : ℝ), (0 : Fin d → ℝ))
  have hl : ∀ x, l x = (1, x) := fun x => by simp [l]
  have h1 : affineSpan ℝ (Set.range v) ≤ S.toAffineSubspace.comap l := by
    rw [affineSpan_le]
    rintro _ ⟨i, rfl⟩
    show l (v i) ∈ S
    rw [hl]
    exact Submodule.subset_span ⟨v i, subset_convexHull ℝ _ ⟨i, rfl⟩, rfl⟩
  have h2 : ∀ x : Fin d → ℝ, ((1 : ℝ), x) ∈ S := fun x => by
    have : x ∈ S.toAffineSubspace.comap l := h1 (h ▸ AffineSubspace.mem_top ℝ _ x)
    have h3 : l x ∈ S := this
    rwa [hl] at h3
  rw [eq_top_iff]
  rintro ⟨t, x⟩ -
  have h3 : ((t : ℝ), x) = (t - 1) • ((1 : ℝ), (0 : Fin d → ℝ)) + (1, x) := by
    ext <;> simp
  rw [h3]
  exact S.add_mem (S.smul_mem _ (h2 0)) (h2 x)

/-- exposed sets are the zero sets of the linear forms on `ℝ × X` that are nonnegative on the lifted set -/
theorem exposed_iff {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {C F : Set X} :
    IsExposed ℝ C F ↔ ∃ L : ℝ × X →ₗ[ℝ] ℝ, (∀ x ∈ C, 0 ≤ L (1, x)) ∧ F = {x ∈ C | L (1, x) = 0} :=
  ⟨fun h => (homogeneous_faces C ⟨F, h⟩).2, fun h => ((homogeneous_faces C).symm ⟨F, h⟩).2⟩

theorem lin_split {X : Type} [AddCommGroup X] [Module ℝ X] (L : ℝ × X →ₗ[ℝ] ℝ) (x : X) :
    L (1, x) = L (1, 0) + L (0, x) := by
  rw [← map_add]; simp

/-- index faces by linear forms on `ℝ × ℝ^d` -/
theorem isFace_iff {ι : Type} {d : ℕ} {v : ι → Fin d → ℝ} {Z : Set ι} :
    PU8.IsFace v Z ↔ ∃ L : ℝ × (Fin d → ℝ) →ₗ[ℝ] ℝ, (∀ i, 0 ≤ L (1, v i)) ∧ Z = {i | L (1, v i) = 0} := by
  constructor
  · rintro ⟨b, a, h1, h2⟩
    let L : ℝ × (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun p => b * p.1 + ∑ k, a k * p.2 k
        map_add' := fun p q => by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun c p => by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun k _ => by ring }
    have hL : ∀ x, L (1, x) = b + ∑ k, a k * x k := fun x => by
      show b * 1 + _ = _
      rw [mul_one]
    exact ⟨L, fun i => by rw [hL]; exact h1 i, by simp only [hL]; exact h2⟩
  · rintro ⟨L, h1, h2⟩
    have hL : ∀ x : Fin d → ℝ, L (1, x) = L (1, 0) + ∑ k, L (0, Pi.single k 1) * x k := fun x => by
      rw [lin_split]
      congr 1
      exact lin_repr (L.comp (LinearMap.inr ℝ ℝ (Fin d → ℝ))) x
    exact ⟨L (1, 0), fun k => L (0, Pi.single k 1), fun i => by rw [← hL]; exact h1 i, by simp only [← hL]; exact h2⟩

/-- a form that is nonnegative at the listed points is nonnegative on the hull, and its zero set on the hull is the hull of the
listed points in it -/
theorem hull_zero {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (L : ℝ × (Fin d → ℝ) →ₗ[ℝ] ℝ) (h : ∀ i, 0 ≤ L (1, v i)) :
    (∀ x ∈ convexHull ℝ (Set.range v), 0 ≤ L (1, x)) ∧
      {x ∈ convexHull ℝ (Set.range v) | L (1, x) = 0} = convexHull ℝ (v '' {i | L (1, v i) = 0}) := by
  have key : ∀ t : ι → ℝ, ∑ i, t i = 1 → L (1, ∑ i, t i • v i) = ∑ i, t i * L (1, v i) := fun t ht => by
    have : ((1 : ℝ), ∑ i, t i • v i) = ∑ i, t i • ((1 : ℝ), v i) := by
      apply Prod.ext
      · simp [Prod.fst_sum, ht]
      · simp [Prod.snd_sum]
    rw [this, map_sum]
    simp only [map_smul, smul_eq_mul]
  constructor
  · intro x hx
    rw [← Set.image_univ, mem_hull] at hx
    obtain ⟨t, h0, -, h1, rfl⟩ := hx
    rw [key t h1]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (h0 i) (h i)
  · ext x
    constructor
    · rintro ⟨hx, h2⟩
      rw [← Set.image_univ, mem_hull] at hx
      obtain ⟨t, h0, -, h1, rfl⟩ := hx
      rw [key t h1, Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (h0 i) (h i)] at h2
      rw [mem_hull]
      exact ⟨t, h0, fun i hi => (mul_eq_zero.1 (h2 i (Finset.mem_univ i))).resolve_right hi, h1, rfl⟩
    · intro hx
      refine ⟨convexHull_mono (Set.image_subset_range _ _) hx, ?_⟩
      rw [mem_hull] at hx
      obtain ⟨t, h0, hZ, h1, rfl⟩ := hx
      rw [key t h1]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : L (1, v i) = 0
      · rw [hi, mul_zero]
      · rw [hZ i hi, zero_mul]

/-- the index faces, ordered by inclusion, are the library's face lattice of the hull -/
noncomputable def faceIso {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : ConvexIndependent ℝ v) :
    {Z : Set ι // PU8.IsFace v Z} ≃o Faces (convexHull ℝ (Set.range v)) where
  toFun Z := ⟨convexHull ℝ (v '' Z.1), by
    obtain ⟨L, h1, h2⟩ := isFace_iff.1 Z.2
    rw [h2]
    exact exposed_iff.2 ⟨L, (hull_zero v L h1).1, (hull_zero v L h1).2.symm⟩⟩
  invFun F := ⟨{i | v i ∈ F.1}, by
    obtain ⟨L, h1, h2⟩ := exposed_iff.1 F.2
    have hP : ∀ i, v i ∈ convexHull ℝ (Set.range v) := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
    refine isFace_iff.2 ⟨L, fun i => h1 _ (hP i), ?_⟩
    ext i
    show v i ∈ F.1 ↔ _
    rw [h2]
    exact ⟨fun h => h.2, fun h => ⟨hP i, h⟩⟩⟩
  left_inv Z := by
    apply Subtype.ext
    ext i
    exact hv.mem_convexHull_iff Z.1 i
  right_inv F := by
    apply Subtype.ext
    obtain ⟨L, h1, h2⟩ := exposed_iff.1 F.2
    have hP : ∀ i, v i ∈ convexHull ℝ (Set.range v) := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
    have h3 : {i | v i ∈ F.1} = {i | L (1, v i) = 0} := by
      ext i
      show v i ∈ F.1 ↔ _
      rw [h2]
      exact ⟨fun h => h.2, fun h => ⟨hP i, h⟩⟩
    show convexHull ℝ (v '' {i | v i ∈ F.1}) = F.1
    rw [h3, ← (hull_zero v L fun i => h1 _ (hP i)).2, ← h2]
  map_rel_iff' {Z W} := by
    constructor
    · intro h i hi
      have h' : convexHull ℝ (v '' Z.1) ⊆ convexHull ℝ (v '' W.1) := h
      exact (hv.mem_convexHull_iff _ _).1 (h' ((hv.mem_convexHull_iff _ _).2 hi))
    · intro h
      have h' : Z.1 ⊆ W.1 := h
      exact convexHull_mono (Set.image_mono h')

/-- a linear map that carries the lifted listed points to positive multiples of lifted points of a convex set does so on the hull -/
theorem hull_rays {ι : Type} {d : ℕ} {w : ι → Fin d → ℝ} {P : Set (Fin d → ℝ)} (hP : Convex ℝ P)
    (g : ℝ × (Fin d → ℝ) →ₗ[ℝ] ℝ × (Fin d → ℝ)) (h : ∀ i, ∃ y ∈ P, ∃ a : ℝ, 0 < a ∧ g (1, w i) = a • ((1 : ℝ), y)) :
    ∀ x ∈ convexHull ℝ (Set.range w), ∃ y ∈ P, ∃ a : ℝ, 0 < a ∧ g (1, x) = a • ((1 : ℝ), y) := by
  refine convexHull_min (t := {x | ∃ y ∈ P, ∃ a : ℝ, 0 < a ∧ g (1, x) = a • ((1 : ℝ), y)}) ?_ ?_
  · rintro _ ⟨i, rfl⟩; exact h i
  · rintro x1 ⟨y1, m1, a1, p1, e1⟩ x2 ⟨y2, m2, a2, p2, e2⟩ s t hs ht hst
    have hT : 0 < s * a1 + t * a2 := by
      rcases hs.eq_or_lt with h0 | h0
      · have : t = 1 := by linarith
        rw [← h0, this]; linarith
      · have := mul_pos h0 p1
        have := mul_nonneg ht p2.le
        linarith
    refine ⟨(s * a1 / (s * a1 + t * a2)) • y1 + (t * a2 / (s * a1 + t * a2)) • y2,
      hP m1 m2 (div_nonneg (mul_nonneg hs p1.le) hT.le) (div_nonneg (mul_nonneg ht p2.le) hT.le)
        (by rw [← add_div]; exact div_self hT.ne'), s * a1 + t * a2, hT, ?_⟩
    have h1 : ((1 : ℝ), s • x1 + t • x2) = s • ((1 : ℝ), x1) + t • ((1 : ℝ), x2) := by
      apply Prod.ext
      · simp [hst]
      · simp
    rw [h1, map_add, map_smul, map_smul, e1, e2]
    apply Prod.ext
    · simp
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_add, smul_smul]
      rw [mul_div_cancel₀ _ hT.ne', mul_div_cancel₀ _ hT.ne']

/-- a set of homogeneous rank `d + 1` has a linear chart into `ℝ × ℝ^d` that keeps the first coordinate -/
theorem exists_chart {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {Q : Set Y} {d : ℕ}
    (hd : Module.finrank ℝ (HomSpace Q) = d + 1) :
    ∃ A : ℝ × Y →ₗ[ℝ] ℝ × (Fin d → ℝ), (∀ z ∈ HomSpace Q, A z = 0 → z = 0) ∧ ∀ z ∈ HomSpace Q, (A z).1 = z.1 := by
  have hQ : Q.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : HomSpace Q = ⊥ := by rw [HomSpace, h, Set.image_empty, Submodule.span_empty]
    rw [this, finrank_bot] at hd
    omega
  obtain ⟨x, hx⟩ := hQ
  let p : HomSpace Q →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ Y).comp (HomSpace Q).subtype
  let w0 : HomSpace Q := homogenize ⟨x, hx⟩
  have hw0 : p w0 = 1 := rfl
  have hsurj : Function.Surjective p := fun t => ⟨t • w0, by rw [map_smul, hw0, smul_eq_mul, mul_one]⟩
  have hker : Module.finrank ℝ (LinearMap.ker p) = Module.finrank ℝ (Fin d → ℝ) := by
    have h1 := p.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, hd] at h1
    rw [Module.finrank_fin_fun]
    omega
  have : Module.Free ℝ (LinearMap.ker p) := by
    let _ : AddCommGroup (LinearMap.ker p) := Submodule.addCommGroup _
    exact Module.Free.of_divisionRing ℝ (LinearMap.ker p)
  let e := LinearEquiv.ofFinrankEq _ _ hker
  let q : HomSpace Q →ₗ[ℝ] LinearMap.ker p :=
    (LinearMap.id - p.smulRight w0).codRestrict _ fun z => by
      simp [LinearMap.mem_ker, hw0]
  obtain ⟨A, hA⟩ := (p.prod (e.toLinearMap.comp q)).exists_extend
  have hA' : ∀ z : HomSpace Q, A z.1 = (p z, e (q z)) := fun z => by
    have := LinearMap.congr_fun hA z
    exact this
  refine ⟨A, fun z hz h0 => ?_, fun z hz => ?_⟩
  · have h1 := hA' ⟨z, hz⟩
    rw [h0] at h1
    have h2 : p ⟨z, hz⟩ = 0 := (congrArg Prod.fst h1).symm
    have h3 : e (q ⟨z, hz⟩) = 0 := (congrArg Prod.snd h1).symm
    have h4 : q ⟨z, hz⟩ = 0 := e.map_eq_zero_iff.1 h3
    have h5 : (⟨z, hz⟩ : HomSpace Q) - p ⟨z, hz⟩ • w0 = 0 := congrArg Subtype.val h4
    rw [h2, zero_smul, sub_zero] at h5
    exact congrArg Subtype.val h5
  · have h1 := hA' ⟨z, hz⟩
    exact congrArg Prod.fst h1

/-- the image of a polytope in a chart, with the same face lattice -/
theorem chart_faces {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {Q : Set Y} {d : ℕ}
    (A : ℝ × Y →ₗ[ℝ] ℝ × (Fin d → ℝ)) (h0 : ∀ z ∈ HomSpace Q, A z = 0 → z = 0) (h1 : ∀ z ∈ HomSpace Q, (A z).1 = z.1) :
    Nonempty (Faces Q ≃o Faces ((fun x => (A (1, x)).2) '' Q)) := by
  set q : Y → Fin d → ℝ := fun x => (A (1, x)).2 with hq
  have hm : ∀ x ∈ Q, ((1 : ℝ), x) ∈ HomSpace Q := fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
  have hA : ∀ x ∈ Q, A (1, x) = (1, q x) := fun x hx => Prod.ext (h1 _ (hm x hx)) rfl
  have hinj : ∀ x ∈ Q, ∀ y ∈ Q, q x = q y → x = y := fun x hx y hy h => by
    have h2 : A ((1, x) - (1, y)) = 0 := by rw [map_sub, hA x hx, hA y hy, h, sub_self]
    have h3 := h0 _ (Submodule.sub_mem _ (hm x hx) (hm y hy)) h2
    exact congrArg Prod.snd (sub_eq_zero.1 h3)
  have hker : LinearMap.ker (A.comp (HomSpace Q).subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    exact Subtype.ext (h0 z.1 z.2 hz)
  obtain ⟨S, hS⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  have hS' : ∀ x (hx : x ∈ Q), (S (1, q x)).1 = (1, x) := fun x hx => by
    have := LinearMap.congr_fun hS ⟨(1, x), hm x hx⟩
    rw [← hA x hx]
    exact congrArg Subtype.val this
  refine ⟨{ toFun := fun F => ⟨q '' F.1, ?_⟩, invFun := fun G => ⟨{x ∈ Q | q x ∈ G.1}, ?_⟩, left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_ }⟩
  · obtain ⟨L, k1, k2⟩ := exposed_iff.1 F.2
    refine exposed_iff.2 ⟨(L.comp (HomSpace Q).subtype).comp S, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      show 0 ≤ L (S (1, q x)).1
      rw [hS' x hx]; exact k1 x hx
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [k2] at hx
        refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
        show L (S (1, q x)).1 = 0
        rw [hS' x hx.1]; exact hx.2
      · rintro ⟨⟨x, hx, rfl⟩, h⟩
        have h' : L (S (1, q x)).1 = 0 := h
        rw [hS' x hx] at h'
        exact ⟨x, by rw [k2]; exact ⟨hx, h'⟩, rfl⟩
  · obtain ⟨L, k1, k2⟩ := exposed_iff.1 G.2
    refine exposed_iff.2 ⟨L.comp A, fun x hx => ?_, ?_⟩
    · show 0 ≤ L (A (1, x))
      rw [hA x hx]; exact k1 _ ⟨x, hx, rfl⟩
    · ext x
      constructor
      · rintro ⟨hx, h⟩
        rw [k2] at h
        refine ⟨hx, ?_⟩
        show L (A (1, x)) = 0
        rw [hA x hx]; exact h.2
      · rintro ⟨hx, h⟩
        have h' : L (A (1, x)) = 0 := h
        rw [hA x hx] at h'
        exact ⟨hx, by rw [k2]; exact ⟨⟨x, hx, rfl⟩, h'⟩⟩
  · intro F
    have hF : F.1 ⊆ Q := F.2.subset
    apply Subtype.ext
    ext x
    constructor
    · rintro ⟨hx, y, hy, h⟩
      rwa [← hinj y (hF hy) x hx h]
    · intro hx
      exact ⟨hF hx, x, hx, rfl⟩
  · intro G
    apply Subtype.ext
    ext y
    constructor
    · rintro ⟨x, ⟨-, h⟩, rfl⟩; exact h
    · intro hy
      obtain ⟨x, hx, rfl⟩ := G.2.subset hy
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · intro F G
    constructor
    · intro h x hx
      have h' : q '' F.1 ⊆ q '' G.1 := h
      obtain ⟨y, hy, he⟩ := h' ⟨x, hx, rfl⟩
      rwa [← hinj y (G.2.subset hy) x (F.2.subset hx) he]
    · intro h
      exact Set.image_mono h

/-- each realization of the face lattice of a projectively unique listed polytope, in any space, is carried onto the lifted polytope -/
theorem realize {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ} (hv : PU8.IsPolytope v) (hu : PU8.ProjectivelyUnique v)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {Q T : Set Y} (hT : T.Finite)
    (hQ : convexHull ℝ T = Q) (e : Faces (convexHull ℝ (Set.range v)) ≃o Faces Q) :
    ∃ (u : HomSpace Q ≃ₗ[ℝ] Submodule.span ℝ (liftPoint '' convexHull ℝ (Set.range v)))
      (f : Q ≃ (liftPoint '' convexHull ℝ (Set.range v) : Set (ℝ × (Fin d → ℝ)))),
      ∀ x, ∃ a : ℝ, 0 < a ∧ (u (homogenize x)).1 = a • (f x).1 := by
  have htop : Submodule.span ℝ (liftPoint '' convexHull ℝ (Set.range v)) = ⊤ := homSpace_top hv.1
  -- the dimension is read off the face lattice
  have hdim : Module.finrank ℝ (HomSpace Q) = d + 1 := by
    have h1 := Cut.total_le (tested_hull (Set.finite_range v) rfl) (LinearMap.fst ℝ ℝ (Fin d → ℝ)) (fun _ _ => rfl)
      ((homogeneous_faces _).symm.trans (e.trans (homogeneous_faces Q)))
    have h2 := Cut.total_le (tested_hull hT hQ) (LinearMap.fst ℝ ℝ Y) (fun _ _ => rfl)
      ((homogeneous_faces Q).symm.trans (e.symm.trans (homogeneous_faces _)))
    have h3 : Module.finrank ℝ (Submodule.span ℝ (liftPoint '' convexHull ℝ (Set.range v))) = d + 1 := by
      rw [htop, finrank_top, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, add_comm]
    rw [h3] at h1 h2
    exact le_antisymm h2 h1
  obtain ⟨A, hA0, hA1⟩ := exists_chart hdim
  obtain ⟨E⟩ := chart_faces A hA0 hA1
  set q : Y → Fin d → ℝ := fun x => (A (1, x)).2 with hq
  have hm : ∀ x ∈ Q, ((1 : ℝ), x) ∈ HomSpace Q := fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
  have hA : ∀ x ∈ Q, A (1, x) = (1, q x) := fun x hx => Prod.ext (hA1 _ (hm x hx)) rfl
  -- the image is a d-polytope
  have hqT : q '' Q = convexHull ℝ (q '' T) := by
    let Aq : Y →ᵃ[ℝ] (Fin d → ℝ) := ((LinearMap.snd ℝ ℝ (Fin d → ℝ)).comp (A.comp (LinearMap.inr ℝ ℝ Y))).toAffineMap +
      AffineMap.const ℝ Y (A (1, 0)).2
    have hAq : ∀ x, Aq x = q x := fun x => by
      show (A (0, x)).2 + (A (1, 0)).2 = (A (1, x)).2
      rw [← Prod.snd_add, ← map_add]; simp
    have h2 := Aq.image_convexHull T
    rw [hQ] at h2
    simpa only [show (Aq : Y → Fin d → ℝ) = q from funext hAq] using h2
  have hinj : Function.Injective (A.comp (HomSpace Q).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact Subtype.ext (hA0 z.1 z.2 hz)
  have hspan : affineSpan ℝ (q '' Q) = ⊤ := by
    have hr : LinearMap.range (A.comp (HomSpace Q).subtype) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hinj, hdim, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, add_comm]
    obtain ⟨x0, hx0⟩ : Q.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have : HomSpace Q = ⊥ := by rw [HomSpace, h, Set.image_empty, Submodule.span_empty]
      rw [this, finrank_bot] at hdim
      omega
    -- each element of the span of the lifted image is `(t, y)` with `y = t • (a point of the affine span)` up to a direction
    rw [eq_top_iff]
    intro y _
    have key : ∀ z ∈ HomSpace Q, (A z).2 - z.1 • q x0 ∈ (affineSpan ℝ (q '' Q)).direction := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ => (A z).2 - z.1 • q x0 ∈ (affineSpan ℝ (q '' Q)).direction) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨x, hx, rfl⟩
        show q x - (1 : ℝ) • q x0 ∈ _
        rw [one_smul]
        exact AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ ⟨x, hx, rfl⟩) (mem_affineSpan ℝ ⟨x0, hx0, rfl⟩)
      · simp
      · intro a b _ _ ha hb
        have : (A (a + b)).2 - (a + b).1 • q x0 = ((A a).2 - a.1 • q x0) + ((A b).2 - b.1 • q x0) := by
          rw [map_add, Prod.snd_add, Prod.fst_add, add_smul]; abel
        rw [this]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        have : (A (c • a)).2 - (c • a).1 • q x0 = c • ((A a).2 - a.1 • q x0) := by
          rw [map_smul, Prod.smul_snd, Prod.smul_fst, smul_sub, smul_smul, smul_eq_mul]
        rw [this]; exact Submodule.smul_mem _ _ ha
    obtain ⟨z, hz⟩ : ((1 : ℝ), y) ∈ LinearMap.range (A.comp (HomSpace Q).subtype) := hr ▸ Submodule.mem_top
    have hz' : A z.1 = (1, y) := hz
    have h2 := key z.1 z.2
    have h3 : z.1.1 = 1 := by rw [← hA1 z.1 z.2, hz']
    rw [hz', h3, one_smul] at h2
    have h4 := AffineSubspace.vadd_mem_of_mem_direction h2 (mem_affineSpan ℝ (⟨x0, hx0, rfl⟩ : q x0 ∈ q '' Q))
    simpa using h4
  obtain ⟨κ, _, w, hw, hwQ⟩ := exists_list ⟨⟨q '' T, hT.image q, hqT⟩, hspan⟩
  -- the isomorphism of the face lattices, and the projective map
  rw [← hwQ] at E
  obtain ⟨σ, hσ, -⟩ := perm_of_iso hv.2 hw.2 (((faceIso v hv.2).trans (e.trans E)).trans (faceIso w hw.2).symm)
  obtain ⟨g, k, hg⟩ := hu κ w hw σ hσ
  have hg' : ∀ i, g.symm (1, w (σ i)) = (k i)⁻¹ • ((1 : ℝ), v i) := fun i => by
    rw [LinearEquiv.symm_apply_eq, map_smul, (hg i).2, inv_smul_smul₀ (hg i).1.ne']
  let m : HomSpace Q →ₗ[ℝ] ℝ × (Fin d → ℝ) := g.symm.toLinearMap.comp (A.comp (HomSpace Q).subtype)
  have hmi : Function.Injective m := g.symm.injective.comp hinj
  have hmx : ∀ x : Q, m (homogenize x) = g.symm (1, q x.1) := fun x => by
    show g.symm (A (1, x.1)) = _
    rw [hA x.1 x.2]
  let l : (Fin d → ℝ) →ᵃ[ℝ] ℝ × (Fin d → ℝ) :=
    (LinearMap.inr ℝ ℝ (Fin d → ℝ)).toAffineMap + AffineMap.const ℝ (Fin d → ℝ) ((1 : ℝ), (0 : Fin d → ℝ))
  have hl : (l : (Fin d → ℝ) → ℝ × (Fin d → ℝ)) = liftPoint := funext fun x => by simp [l, liftPoint]
  have hK : convexHull ℝ (liftPoint '' Set.range v) = liftPoint '' convexHull ℝ (Set.range v) := by
    rw [← hl]; exact (l.image_convexHull _).symm
  obtain ⟨f, hf⟩ := ray_bijection (hQ ▸ convex_convexHull ℝ T) hK (LinearMap.fst ℝ ℝ (Fin d → ℝ))
    (by rintro _ ⟨x, -, rfl⟩; rfl) m hmi
    (fun x => by
      have hx : q x.1 ∈ convexHull ℝ (Set.range w) := by rw [hwQ]; exact ⟨x.1, x.2, rfl⟩
      obtain ⟨y, hy, a, ha, h⟩ := hull_rays (convex_convexHull ℝ (Set.range v)) g.symm.toLinearMap (w := w) (fun j => by
        obtain ⟨i, rfl⟩ := σ.surjective j
        exact ⟨v i, subset_convexHull ℝ _ ⟨i, rfl⟩, (k i)⁻¹, inv_pos.2 (hg i).1, hg' i⟩) _ hx
      exact ⟨(1, y), ⟨y, hy, rfl⟩, a, ha, by rw [hmx]; exact h⟩)
    (by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have hx : w (σ i) ∈ q '' Q := by rw [← hwQ]; exact subset_convexHull ℝ _ ⟨σ i, rfl⟩
      obtain ⟨x, hx, h⟩ := hx
      exact ⟨⟨x, hx⟩, (k i)⁻¹, inv_pos.2 (hg i).1, by rw [hmx]; show g.symm (1, q x) = _; rw [h]; exact hg' i⟩)
  have hmr : LinearMap.range m = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hmi, hdim, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, add_comm]
  refine ⟨(LinearEquiv.ofInjective m hmi).trans (LinearEquiv.ofEq _ _ (hmr.trans htop.symm)), f, fun x => ?_⟩
  obtain ⟨a, ha, h⟩ := hf x
  exact ⟨a, ha, h⟩

/-- **Bridge, projective uniqueness.** A listed polytope that is projectively unique in the sense of this file has a hull that is projectively
unique in the sense of the module Library.PolytopeCones.ProjectivelyUnique: any two realizations of its face lattice, in any two spaces, are projectively equivalent. -/
theorem bridge_unique {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ} (hv : PU8.IsPolytope v) (hu : PU8.ProjectivelyUnique v) :
    WeightedSlack.ProjectivelyUnique (convexHull ℝ (Set.range v)) := by
  intro Y Z _ _ _ _ _ _ Q T R H hT hQ hH hR e e'
  obtain ⟨u, f, h1⟩ := realize hv hu hT hQ e
  obtain ⟨u', f', h2⟩ := realize hv hu hH hR e'
  exact projective_between u u' f f' h1 h2

end PU8.Lib
