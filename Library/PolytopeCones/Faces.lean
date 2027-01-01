/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. Let C be a set of points and v a map from the points to a real vector space V. A cut of (C, v) is a set F of the form {x in C : f(v(x)) = 0} for a linear form f that is >= 0 at v(x) for all x in C. The cuts are ordered by inclusion. The space of a cut F is the span of v(F), and its height is the dimension of the space. (C, v) is Tested if there is a finite subset K of C such that each linear form that is >= 0 on v(K) is >= 0 on v(C). For a set Q in a normed space X, the lift of a point x is the vector (1, x) of R x X; HomSpace(Q) is the span of the lifts of the points of Q, and homogenize(x) is the lift of x in Q as an element of it.

subset. By definition a cut is a subset of C.

in_space, of_space, strict. If x in C has v(x) in the space of a cut F, then x is in F, because the form of F is 0 on the space of F. So for F < G (strict inclusion) the space of F is strictly smaller than the space of G: otherwise a point of G outside of F would be in F. If V has finite dimension, height F < height G.

interpolate. Let F < G and height F + 1 < height G. Take x in G, not in F.
(1) direction_away: the space P spanned by the space of F and v(x) has the dimension height F + 1. So some y in G has v(y) outside of P. So there is a linear form g that is 0 on v(F) and at v(x), with g(v(y)) = 1.
(2) Let f and q be the forms of F and G, and K the finite test set. By 'suppress' there is a real number a with g(v(z)) - a q(v(z)) <= 0 for all z in K with q(v(z)) > 0. Put d = g - a q. On G the form q is 0, so d = g there. d is positive at some z in K: otherwise -d would be >= 0 on K, so >= 0 on C by the test, but it is -1 at y.
(3) 'contact': let t be the smallest value of f/d over the z in K with d(v(z)) > 0, taken at p. Then l = f - t d is >= 0 on K and 0 at p. By the test l >= 0 on C.
(4) Let H be the cut of l + q. As both are >= 0 on C, H is the set of the z in G with l(v(z)) = 0. So H is contained in G. H contains F, because f and d are 0 on F. As d(v(p)) > 0, (2) gives q(v(p)) = 0, so p is in G and in H; p is not in F, because d(v(p)) = g(v(p)) would be 0 on F. The point x is not in H, because d(v(x)) = 0 and f(v(x)) is not 0. So F < H < G. This is 'interpolate_away', and 'interpolate' follows.

interval_le and total_le. Let (C, v) be Tested and let e be an isomorphism of the ordered set of the cuts of (C, v) onto that of (D, w). For F <= G, height G - height F <= height e(G) - height e(F): use induction on height G - height F. If F = G it is clear. If height G = height F + 1, it follows from height e(F) < height e(G). In the other case take H from 'interpolate' and add the two inequalities for F < H and H < G. Now let r be a linear form with r(v(x)) = 1 for all x in C. Then the empty set is a cut with the height 0. e carries the full cut C to the full cut D. So the inequality for the pair (empty cut, C) gives dim span v(C) <= dim span w(D).

tested_hull. Let K be finite with the convex hull C. The lift is compatible with convex combinations. If f >= 0 at the lifts of the points of K, the set of the x with f(1, x) >= 0 is convex and contains K. So it contains C.

affine_faces and homogeneous_faces. In finite dimension the exposed faces of C (with the empty set) are the sets {x in C : b + f(x) = 0} for the affine functions b + f that are >= 0 on C. So the ordered set of the exposed faces of C is the ordered set of the cuts of C for the lift.

ray_bijection. Choose for each x in Q a point y(x) in P and a(x) > 0 with m(homogenize(x)) = a(x) y(x). The map x -> y(x) is injective: if y(x) = y(z), then the homogenizations of x and z are proportional, because m is injective, and the first coordinate 1 gives x = z. It is surjective: the set of the positive multiples of the homogenized points of Q is convex (convex_rays), so its image under m is convex. By the last hypothesis it contains K, so it contains the convex hull P. So for z in P there are x in Q and b > 0 with b a(x) y(x) = z, and the form r, which is 1 on P, gives b a(x) = 1 and y(x) = z.

projective_between. Compose u with the inverse of v, and f with the inverse of g. For x in Q let y be the point of R with g(y) = f(x). Then u(homogenize(x)) = a f(x) and v(homogenize(y)) = b f(x) with a, b > 0. So v^(-1) u carries homogenize(x) to (a/b) homogenize(y).

=== STATEMENTS
* subset : Let C be a set of points, v a map from the points to a real vector space V, and F a cut: F = {x in C : f(v(x)) = 0} for a linear form f on V with f(v(x)) >= 0 for all x in C. Then F is a subset of C.
  Reader verdict: FAITHFUL
* interpolate : Let V be a real vector space of finite dimension, C a set of points and v a map from the points to V. Suppose that there is a finite subset K of C such that each linear form that is >= 0 on v(K) is >= 0 on v(C). Let F and G be cuts of (C, v) with F < G (strict inclusion) and dim span v(F) + 1 < dim span v(G). Then there is a cut H with F < H < G.
  Reader verdict: FAITHFUL
* total_le : Let V and W be real vector spaces of finite dimension, C and D sets of points with maps v to V and w to W. Suppose that (C, v) has a finite test set as in 'interpolate', that a linear form r on V has r(v(x)) = 1 for all x in C, and that there is an isomorphism of the ordered set of the cuts of (C, v) onto the ordered set of the cuts of (D, w). Then dim span v(C) <= dim span w(D).
  Reader verdict: FAITHFUL
* tested_hull : Let X be a real normed space, K a finite subset and C the convex hull of K. Then for the lift x -> (1, x) into R x X the pair (C, lift) has a finite test set: there is a finite subset K' of C such that each linear form on R x X that is >= 0 at the lifts of the points of K' is >= 0 at the lifts of all points of C.
  Reader verdict: FAITHFUL
* ray_bijection : Let Q be a convex set in a real normed space, V a real vector space, K a subset of V and P its convex hull. Let r be a linear form on V with r(y) = 1 for all y in P. Let m be an injective linear map from HomSpace(Q) (the span of the vectors (1, x), x in Q) to V. Suppose that for each x in Q there are y in P and a > 0 with m(1, x) = a y, and that for each y in K there are x in Q and a > 0 with m(1, x) = a y. Then there is a bijection f from Q to P such that for each x in Q there is a > 0 with m(1, x) = a f(x).
  Reader verdict: FAITHFUL
* projective_between : Let Q and R be sets in real normed spaces and P a set in a real vector space. Let u and v be linear isomorphisms from HomSpace(Q) and from HomSpace(R) onto the span of P, and let f from Q to P and g from R to P be bijections, such that for each x in Q there is a > 0 with u(1, x) = a f(x), and for each y in R there is b > 0 with v(1, y) = b g(y). Then Q and R are projectively equivalent: there are a linear isomorphism m from HomSpace(Q) onto HomSpace(R) and a bijection f' from Q to R such that for each x in Q there is a > 0 with m(1, x) = a (1, f'(x)).
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the other files of `Library/` use. -/

set_option autoImplicit false

set_option relaxedAutoImplicit false

set_option pp.unicode.fun true

section

attribute [-instance] Finset.instAddTorsorForall

end

section

attribute [-instance] Finset.instAddTorsorForall

end

section

attribute [-instance] Finset.instAddTorsorForall

end

section

attribute [-instance] Finset.instAddTorsorForall

end

section

attribute [-instance] Finset.instAddTorsorForall

end

section

noncomputable section

open Module

open scoped Classical

namespace WeightedSlack

variable {X V : Type} [AddCommGroup V] [Module ℝ V]

abbrev Cut (C : Set X) (v : X → V) :=
  {F : Set X // ∃ f : V →ₗ[ℝ] ℝ, (∀ x ∈ C, 0 ≤ f (v x)) ∧ F = {x ∈ C | f (v x) = 0}}

def Tested (C : Set X) (v : X → V) : Prop :=
  ∃ K : Finset X, (∀ x ∈ K, x ∈ C) ∧ ∀ f : V →ₗ[ℝ] ℝ,
    (∀ x ∈ K, 0 ≤ f (v x)) → ∀ x ∈ C, 0 ≤ f (v x)

namespace Cut

variable {C : Set X} {v : X → V}

def space (F : Cut C v) : Submodule ℝ V := Submodule.span ℝ (v '' F.val)

def height (F : Cut C v) : ℕ := finrank ℝ (space F)

theorem subset (F : Cut C v) : F.val ⊆ C := by
  obtain ⟨f,_,he⟩ := F.property
  rw [he]
  exact fun _ h => h.1

theorem in_space {F : Cut C v} {x : X} (hx : x ∈ F.val) : v x ∈ space F :=
  Submodule.subset_span ⟨x,hx,rfl⟩

theorem of_space {F : Cut C v} {x : X} (hx : x ∈ C) (h : v x ∈ space F) :
    x ∈ F.val := by
  obtain ⟨f,_,he⟩ := F.property
  have hk : space F ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [he] at hy
    exact hy.2
  rw [he]
  exact ⟨hx,hk h⟩

theorem new_point {F G : Cut C v} (h : F < G) : ∃ x ∈ G.val, x ∉ F.val := by
  by_contra! hn
  exact h.not_ge hn

variable [FiniteDimensional ℝ V]

theorem strict {F G : Cut C v} (h : F < G) : height F < height G := by
  by_contra! hn
  have he : space F = space G := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_mono (Set.image_mono h.le)) hn
  obtain ⟨x,hx,hf⟩ := new_point h
  exact hf (of_space (subset G hx) (by rw [he]; exact in_space hx))

theorem direction_away {F G : Cut C v} {x : X} (hx : x ∈ G.val) (hf : x ∉ F.val)
    (hd : height F + 1 < height G) :
    ∃ (g : V →ₗ[ℝ] ℝ) (y : X), y ∈ G.val ∧
      (∀ z ∈ F.val, g (v z) = 0) ∧ g (v x) = 0 ∧ g (v y) = 1 := by
  have hn : v x ∉ space F := fun he => hf (of_space (subset G hx) he)
  let P := space F ⊔ Submodule.span ℝ ({v x} : Set V)
  have hp : finrank ℝ P = height F + 1 := Submodule.finrank_sup_span_singleton hn
  have hy : ∃ y ∈ G.val, v y ∉ P := by
    by_contra! hall
    have hle : space G ≤ P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      exact hall y hy
    exact hd.not_ge (hp ▸ (Submodule.finrank_mono hle : height G ≤ finrank ℝ P))
  obtain ⟨y,hy,hout⟩ := hy
  have hne : P.mkQ (v y) ≠ 0 := by
    intro he
    exact hout (Submodule.Quotient.mk_eq_zero _ |>.mp he)
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℝ hne
  have h0 : ∀ z ∈ P, g (P.mkQ z) = 0 := by
    intro z hz
    rw [show P.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hz,map_zero]
  exact ⟨g.comp P.mkQ,y,hy,fun z hz => h0 _ ((show space F ≤ P from le_sup_left) (in_space hz)),
    h0 _ ((show Submodule.span ℝ ({v x} : Set V) ≤ P from le_sup_right) (Submodule.mem_span_singleton_self (v x))),hg⟩

omit [FiniteDimensional ℝ V] in
theorem suppress (K : Finset X) (f g : X → ℝ) :
    ∃ a : ℝ, ∀ x ∈ K, 0 < f x → g x - a * f x ≤ 0 := by
  obtain ⟨a,ha⟩ := (K.finite_toSet.image (fun x => g x / f x)).bddAbove
  refine ⟨a,fun x hx hf => sub_nonpos.mpr ((div_le_iff₀ hf).mp ?_)⟩
  exact ha (Set.mem_image_of_mem _ hx)

omit [FiniteDimensional ℝ V] in
theorem contact (K : Finset X) (f g : X → ℝ) (hf : ∀ x ∈ K, 0 ≤ f x)
    (hg : ∃ x ∈ K, 0 < g x) :
    ∃ (t : ℝ) (p : X), p ∈ K ∧ 0 < g p ∧ f p - t * g p = 0 ∧
      ∀ x ∈ K, 0 ≤ f x - t * g x := by
  let T := K.filter (fun x => 0 < g x)
  obtain ⟨x,hx,hg⟩ := hg
  obtain ⟨p,hp,hm⟩ := T.exists_min_image (fun z => f z / g z)
    ⟨x,Finset.mem_filter.mpr ⟨hx,hg⟩⟩
  obtain ⟨hk,hg'⟩ := Finset.mem_filter.mp hp
  refine ⟨_,p,hk,hg',sub_eq_zero.mpr (div_mul_cancel₀ (f p) hg'.ne').symm,?_⟩
  intro z hz
  apply sub_nonneg.mpr
  by_cases h : 0 < g z
  · exact (le_div_iff₀ h).mp (hm z (Finset.mem_filter.mpr ⟨hz,h⟩))
  · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hf p hk) hg'.le)
      (le_of_not_gt h)).trans (hf z hz)

theorem interpolate_away (hc : Tested C v) {F G : Cut C v} (h : F < G)
    (hd : height F + 1 < height G) {x : X} (hx : x ∈ G.val) (hxf : x ∉ F.val) :
    ∃ H : Cut C v, F < H ∧ H ≤ G ∧ x ∉ H.val := by
  obtain ⟨K,hK,test⟩ := hc
  obtain ⟨g,y,hy,hg,hgx,hgy⟩ := direction_away hx hxf hd
  obtain ⟨f,hf,ef⟩ := F.property
  obtain ⟨q,hq,eq⟩ := G.property
  obtain ⟨a,ha⟩ := suppress K (fun z => q (v z)) (fun z => g (v z))
  let d := g - a • q
  have hdg (z : X) (hz : z ∈ G.val) : d (v z) = g (v z) := by
    rw [eq] at hz
    change g (v z) - a * q (v z) = _
    rw [hz.2,mul_zero,sub_zero]
  have pos : ∃ z ∈ K, 0 < d (v z) := by
    by_contra! hn
    have hneg := test (-d) (fun z hz => by simpa using hn z hz) y (subset G hy)
    simp [hdg y hy,hgy] at hneg
    exact one_pos.not_ge hneg
  obtain ⟨t,p,hp,hpos,he,hn⟩ := contact K (fun z => f (v z)) (fun z => d (v z))
    (fun z hz => hf _ (hK z hz)) pos
  let l := f - t • d
  have hl : ∀ z ∈ C, 0 ≤ l (v z) := test l hn
  let H : Cut C v := ⟨{z ∈ C | (l + q) (v z) = 0},l+q,
    fun z hz => add_nonneg (hl z hz) (hq z hz),rfl⟩
  have hH (z : X) : z ∈ H.val ↔ z ∈ G.val ∧ l (v z) = 0 := by
    rw [eq]
    change (z ∈ C ∧ l (v z) + q (v z) = 0) ↔ _
    constructor
    · rintro ⟨hz,hs⟩
      have := hl z hz
      have := hq z hz
      exact ⟨⟨hz,by linarith⟩,by linarith⟩
    · rintro ⟨⟨hz,hqz⟩,hlz⟩
      exact ⟨hz,by rw [hqz,hlz,add_zero]⟩
  have hpg : p ∈ G.val := by
    rw [eq]
    refine ⟨hK _ hp,le_antisymm (le_of_not_gt ?_) (hq _ (hK _ hp))⟩
    exact fun hq' => hpos.not_ge (ha p hp hq')
  refine ⟨H,lt_of_le_not_ge ?_ ?_,?_,?_⟩
  · intro z hz
    refine (hH z).mpr ⟨h.le hz,?_⟩
    change f (v z) - t * d (v z) = 0
    rw [hdg z (h.le hz),hg z hz,mul_zero,sub_zero]
    rw [ef] at hz
    exact hz.2
  · intro hsub
    have hpf : p ∈ F.val := hsub ((hH p).mpr ⟨hpg,he⟩)
    rw [hdg p hpg,hg p hpf] at hpos
    exact lt_irrefl _ hpos
  · exact fun z hz => ((hH z).mp hz).1
  · intro hsub
    have hz := ((hH x).mp hsub).2
    change f (v x) - t * d (v x) = 0 at hz
    rw [hdg x hx,hgx,mul_zero,sub_zero] at hz
    exact hxf (by rw [ef]; exact ⟨subset G hx,hz⟩)

theorem interpolate (hc : Tested C v) {F G : Cut C v} (h : F < G)
    (hd : height F + 1 < height G) : ∃ H : Cut C v, F < H ∧ H < G := by
  obtain ⟨x,hx,hxf⟩ := new_point h
  obtain ⟨H,ha,hb,hn⟩ := interpolate_away hc h hd hx hxf
  exact ⟨H,ha,lt_of_le_not_ge hb (fun hle => hn (hle hx))⟩

end Cut

end WeightedSlack

end

end

section

noncomputable section

open Module

namespace WeightedSlack.Cut

variable {X Y V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {C : Set X} {D : Set Y} {v : X → V} {w : Y → W}

theorem interval_le (hc : Tested C v) (e : Cut C v ≃o Cut D w)
    {F G : Cut C v} (h : F ≤ G) :
    height G + height (e F) ≤ height F + height (e G) := by
  suffices ∀ n : ℕ, ∀ A B : Cut C v, A ≤ B → height B ≤ height A + n →
      height B + height (e A) ≤ height A + height (e B) from
    this (height G) F G h (by omega)
  intro n
  induction n with
  | zero =>
    intro A B hab hn
    rcases eq_or_lt_of_le hab with rfl|hlt
    · exact le_rfl
    have := strict hlt
    omega
  | succ n ih =>
    intro A B hab hn
    rcases eq_or_lt_of_le hab with rfl|hlt
    · exact le_rfl
    have hel := strict (e.strictMono hlt)
    by_cases hd : height A + 1 < height B
    · obtain ⟨H,ha,hb⟩ := interpolate hc hlt hd
      have h1 := strict ha
      have h2 := strict hb
      have i1 := ih A H ha.le (by omega)
      have i2 := ih H B hb.le (by omega)
      omega
    · omega

def emptyCut (r : V →ₗ[ℝ] ℝ) (hr : ∀ x ∈ C, r (v x) = 1) : Cut C v :=
  ⟨∅,r,fun x hx => (hr x hx).symm ▸ zero_le_one,by
    ext x
    simp only [Set.notMem_empty,Set.mem_ofPred_eq,false_iff]
    rintro ⟨hx,h⟩
    exact one_ne_zero ((hr x hx).symm.trans h)⟩

def fullCut (C : Set X) (v : X → V) : Cut C v :=
  ⟨C,0,fun _ _ => le_rfl,by ext; simp⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem map_full (e : Cut C v ≃o Cut D w) :
    e (fullCut C v) = fullCut D w := by
  refine le_antisymm ?_ ?_
  · exact subset (e (fullCut C v))
  obtain ⟨F,hF⟩ := e.surjective (fullCut D w)
  rw [← hF]
  exact e.monotone (subset F)

theorem height_le (hc : Tested C v) (r : V →ₗ[ℝ] ℝ) (hr : ∀ x ∈ C, r (v x) = 1)
    (e : Cut C v ≃o Cut D w) (F : Cut C v) : height F ≤ height (e F) := by
  have h := interval_le hc e (show emptyCut r hr ≤ F from Set.empty_subset _)
  have h0 : height (emptyCut r hr) = 0 := by
    change finrank ℝ (Submodule.span ℝ (v '' (∅ : Set X))) = 0
    rw [Set.image_empty,Submodule.span_empty,finrank_bot]
  omega

theorem total_le (hc : Tested C v) (r : V →ₗ[ℝ] ℝ) (hr : ∀ x ∈ C, r (v x) = 1)
    (e : Cut C v ≃o Cut D w) :
    finrank ℝ (Submodule.span ℝ (v '' C)) ≤ finrank ℝ (Submodule.span ℝ (w '' D)) := by
  have h := height_le hc r hr e (fullCut C v)
  rw [map_full] at h
  exact h

end WeightedSlack.Cut

end

end

section

noncomputable section

open Module

open scoped Classical

namespace WeightedSlack

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Faces (C : Set X) := {F : Set X // IsExposed ℝ C F}

def liftPoint (x : X) : ℝ × X := (1,x)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem lift_injective : Function.Injective (liftPoint (X := X)) :=
  fun _ _ h => congrArg Prod.snd h

theorem lift_combo (x y : X) (a b : ℝ) (h : a+b = 1) :
    liftPoint (a • x + b • y) = a • liftPoint x + b • liftPoint y := by
  apply Prod.ext
  · change 1 = a * 1 + b * 1
    rw [mul_one,mul_one,h]
  · rfl

theorem tested_hull {K C : Set X} (hf : K.Finite) (he : convexHull ℝ K = C) :
    Tested C liftPoint := by
  have hs : K ⊆ C := he ▸ subset_convexHull ℝ K
  refine ⟨hf.toFinset,fun _ h => hs (hf.mem_toFinset.mp h),?_⟩
  intro f h
  have hc : Convex ℝ {x : X | 0 ≤ f (liftPoint x)} := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ f (liftPoint _)
    rw [lift_combo x y a b hab,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  intro x hx
  rw [← he] at hx
  exact convexHull_min (fun y hy => h y (hf.mem_toFinset.mpr hy)) hc hx

variable [FiniteDimensional ℝ X]

theorem affine_faces {C F : Set X} :
    IsExposed ℝ C F ↔ ∃ (b : ℝ) (f : X →ₗ[ℝ] ℝ),
      (∀ x ∈ C, 0 ≤ b + f x) ∧ F = {x ∈ C | b + f x = 0} := by
  constructor
  · intro he
    rcases F.eq_empty_or_nonempty with rfl|hn
    · exact ⟨1,0,by simp,by ext; simp⟩
    obtain ⟨g,hg⟩ := he hn
    obtain ⟨p,hp⟩ := hn
    rw [hg] at hp
    have hm (x : X) : g p + (-g.toLinearMap) x = g p - g x := (sub_eq_add_neg _ _).symm
    refine ⟨g p,-g.toLinearMap,fun x hx => by rw [hm]; exact sub_nonneg.mpr (hp.2 x hx),?_⟩
    rw [hg]
    ext x
    simp only [Set.mem_ofPred_eq,hm,sub_eq_zero]
    exact ⟨fun h => ⟨h.1,le_antisymm (h.2 p hp.1) (hp.2 x h.1)⟩,
      fun h => ⟨h.1,fun y hy => (hp.2 y hy).trans h.2.le⟩⟩
  · rintro ⟨b,f,h,rfl⟩ ⟨p,hp⟩
    refine ⟨-LinearMap.toContinuousLinearMap f,?_⟩
    ext x
    change (x ∈ C ∧ b + f x = 0) ↔ x ∈ C ∧ ∀ y ∈ C, -f y ≤ -f x
    constructor
    · rintro ⟨hx,hx'⟩
      exact ⟨hx,fun y hy => by linarith only [hx',h y hy]⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨hx,by linarith only [h x hx,hp.2,hx' p hp.1]⟩

def faceOrder {V : Type} [AddCommGroup V] [Module ℝ V] {C : Set X} {v : X → V}
    (h : ∀ F, IsExposed ℝ C F ↔ ∃ f : V →ₗ[ℝ] ℝ, (∀ x ∈ C, 0 ≤ f (v x)) ∧
      F = {x ∈ C | f (v x) = 0}) : Faces C ≃o Cut C v where
  toFun F := ⟨F.val,(h _).mp F.property⟩
  invFun F := ⟨F.val,(h _).mpr F.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def homogeneous_faces (C : Set X) : Faces C ≃o Cut C liftPoint := by
  apply faceOrder
  intro F
  rw [affine_faces]
  constructor
  · rintro ⟨b,f,h,hF⟩
    let l : (ℝ × X) →ₗ[ℝ] ℝ := b • LinearMap.fst ℝ ℝ X + f.comp (LinearMap.snd ℝ ℝ X)
    have eval (x : X) : l (liftPoint x) = b + f x := by
      change b * 1 + f x = _
      rw [mul_one]
    exact ⟨l,fun x hx => by rw [eval]; exact h x hx,by simp only [eval,hF]⟩
  · rintro ⟨l,h,hF⟩
    let f := l.comp (LinearMap.inr ℝ ℝ X)
    have eval (x : X) : l (1,0) + f x = l (liftPoint x) := by
      change l (1,0) + l (0,x) = _
      rw [← map_add]
      simp [liftPoint]
    refine ⟨l (1,0),f,fun x hx => by rw [eval]; exact h x hx,?_⟩
    simp only [eval,hF]

end WeightedSlack

end

end

section

noncomputable section

open Module

namespace WeightedSlack

variable {X Y V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [AddCommGroup V] [Module ℝ V]

def HomSpace (Q : Set X) := Submodule.span ℝ (liftPoint '' Q)

def homogenize {Q : Set X} (x : Q) : HomSpace Q :=
  ⟨liftPoint x.val,Submodule.subset_span ⟨x.val,x.property,rfl⟩⟩

theorem hom_inj {Q : Set X} {x y : Q} {t : ℝ} (h : homogenize x = t • homogenize y) :
    x = y := by
  have ht : 1 = t * 1 := congrArg (fun z : HomSpace Q => z.val.1) h
  rw [mul_one] at ht
  rw [← ht,one_smul] at h
  exact Subtype.ext (lift_injective (congrArg Subtype.val h))

def rays (Q : Set X) : Set (HomSpace Q) :=
  {z | ∃ x : Q, ∃ t : ℝ, 0 < t ∧ z = t • homogenize x}

theorem convex_rays {Q : Set X} (hq : Convex ℝ Q) : Convex ℝ (rays Q) := by
  rintro _ ⟨x,c,hc,rfl⟩ _ ⟨y,d,hd,rfl⟩ a b ha hb hab
  let r := a*c+b*d
  have hr : 0 < r := by
    rcases ha.eq_or_lt with h|h
    · rw [← h,zero_add] at hab
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hc.le)
        (mul_pos (by rw [hab]; exact zero_lt_one) hd)
    · exact add_pos_of_pos_of_nonneg (mul_pos h hc) (mul_nonneg hb hd.le)
  have he : a*c/r + b*d/r = 1 := by rw [← add_div]; exact div_self hr.ne'
  let z : Q := ⟨(a*c/r) • x.val + (b*d/r) • y.val,hq x.property y.property
    (div_nonneg (mul_nonneg ha hc.le) hr.le) (div_nonneg (mul_nonneg hb hd.le) hr.le) he⟩
  refine ⟨z,r,hr,Subtype.ext ?_⟩
  change a • c • liftPoint x.val + b • d • liftPoint y.val =
    r • liftPoint ((a*c/r) • x.val + (b*d/r) • y.val)
  rw [lift_combo _ _ _ _ he,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hr.ne']

theorem ray_bijection {Q : Set X} {P K : Set V} (hq : Convex ℝ Q) (hp : convexHull ℝ K = P)
    (r : V →ₗ[ℝ] ℝ) (hr : ∀ y ∈ P, r y = 1)
    (m : HomSpace Q →ₗ[ℝ] V) (hm : Function.Injective m)
    (h : ∀ x : Q, ∃ y ∈ P, ∃ a : ℝ, 0 < a ∧ m (homogenize x) = a • y)
    (hk : ∀ y ∈ K, ∃ x : Q, ∃ a : ℝ, 0 < a ∧ m (homogenize x) = a • y) :
    ∃ f : Q ≃ P, ∀ x, ∃ a : ℝ, 0 < a ∧ m (homogenize x) = a • (f x).val := by
  choose y hy a ha he using h
  let f : Q → P := fun x => ⟨y x,hy x⟩
  have hinj : Function.Injective f := by
    intro x z heq
    have he' : y x = y z := congrArg Subtype.val heq
    apply hom_inj (t := a x * (a z)⁻¹)
    apply hm
    rw [he x,map_smul,he z,he',smul_smul,mul_assoc,inv_mul_cancel₀ (ha z).ne',mul_one]
  have hle : P ⊆ m '' rays Q := by
    rw [← hp]
    apply convexHull_min _ ((convex_rays hq).linear_image m)
    intro z hz
    obtain ⟨x,b,hb,hxz⟩ := hk z hz
    refine ⟨b⁻¹ • homogenize x,⟨x,b⁻¹,inv_pos.mpr hb,rfl⟩,?_⟩
    rw [map_smul,hxz,inv_smul_smul₀ hb.ne']
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨_,⟨x,b,_,rfl⟩,hx⟩ := hle z.property
    rw [map_smul,he x,smul_smul] at hx
    have hs := congrArg r hx
    rw [map_smul,hr _ (hy x),hr _ z.property,smul_eq_mul,mul_one] at hs
    rw [hs,one_smul] at hx
    exact ⟨x,Subtype.ext hx⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,fun x => ⟨a x,ha x,he x⟩⟩

def ProjectivelyEquivalent (Q : Set X) (R : Set Y) : Prop :=
  ∃ (m : HomSpace Q ≃ₗ[ℝ] HomSpace R) (f : Q ≃ R),
    ∀ x, ∃ a : ℝ, 0 < a ∧ m (homogenize x) = a • homogenize (f x)

theorem projective_between {Q : Set X} {R : Set Y} {P : Set V}
    (u : HomSpace Q ≃ₗ[ℝ] Submodule.span ℝ P) (v : HomSpace R ≃ₗ[ℝ] Submodule.span ℝ P)
    (f : Q ≃ P) (g : R ≃ P)
    (h : ∀ x, ∃ a : ℝ, 0 < a ∧ (u (homogenize x)).val = a • (f x).val)
    (k : ∀ y, ∃ b : ℝ, 0 < b ∧ (v (homogenize y)).val = b • (g y).val) :
    ProjectivelyEquivalent Q R := by
  refine ⟨u.trans v.symm,f.trans g.symm,fun x => ?_⟩
  obtain ⟨a,ha,he⟩ := h x
  obtain ⟨b,hb,hk⟩ := k (g.symm (f x))
  rw [g.apply_symm_apply] at hk
  refine ⟨a * b⁻¹,mul_pos ha (inv_pos.mpr hb),?_⟩
  apply v.injective
  rw [LinearEquiv.trans_apply,v.apply_symm_apply,map_smul,Equiv.trans_apply]
  apply Subtype.ext
  change _ = (a * b⁻¹) • (v _).val
  rw [he,hk,smul_smul,mul_assoc,inv_mul_cancel₀ hb.ne',mul_one]

end WeightedSlack

end

end
