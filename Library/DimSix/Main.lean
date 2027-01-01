/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.DimEight.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

OBJECTS. A homogeneous polytope is a family x : I -> E of vectors in a real vector space. HPoly x means: the vectors span E; some linear form is positive on all of them; and for each i some linear form is 0 at x_i and positive at all x_j with j different from i. HPU x (homogeneous projective uniqueness) means: for every finite-dimensional space E' with the same dimension as E and every family x' : I -> E', if for each form H >= 0 on all x_i there is a form H' >= 0 on all x'_i that vanishes at exactly the same names, then there are a linear isomorphism g from E to E' and numbers k_i > 0 with x'_i = k_i g(x_i). The pyramid pyr x is the family on I with one more name: the new name has the vector (0, 1) of E x R and the name i has the vector (x_i, 0).

HPoly_pyr. The vectors span E x R. If l is positive on the x_i, the form l(v) + t is positive on the pyramid. The apex is separated by l(v), and the name i by H_i(v) + t.

HPU_pyr. Let x' be a family for the pyramid as in the definition. Apply the hypothesis to the form t, which is 0 at the base and positive at the apex: this gives a form T on E' that is 0 on the base vectors x'_i and positive at the apex vector. The kernel of T has the dimension of E. Every form H >= 0 on x extends to H(v) + t on the pyramid, and the transported form restricts to the kernel of T, so HPU x applies to the base vectors in this kernel and gives g and k_i. The map G(v, t) = g(v) + t (apex vector) is injective, because T is positive at the apex vector and 0 on the image of g; the dimensions are equal, so G is an isomorphism. The factors are k_i and 1.

dual_coord. This is linearity: (t, u) = t (1, 0) + sum over k of u_k (0, e_k).

affine_of_homog. Let l be positive on all x_i. Choose e_0 with l(e_0) = 1 and an isomorphism Th from R x R^d to E such that l(Th(t, u)) = t. Let v_i be the second component of Th^(-1)(x_i)/l(x_i), so x_i = l(x_i) Th(1, v_i). Because the x_i span E, the points v_i affinely span R^d. The form that is 0 at x_i and positive at the others separates v_i from the convex hull of the others, so v is a polytope. For uniqueness let w be a polytope with a combinatorial isomorphism s from v. A form H >= 0 on x gives a valid affine inequality for v with a face as zero set; its image under s is a face of w, so there is a form H' >= 0 on the vectors (1, w_(s i)) with the same zero names. HPU x gives g with (1, w_(s i)) = k_i g(x_i), and g composed with Th sends (1, v_i) to 1/(k_i l(x_i)) times (1, w_(s i)), a positive multiple.

HPoly_equiv, HPU_equiv. Both conditions quantify over all names, so a bijection of names transports them; for HPU apply the hypothesis to x' composed with the inverse bijection.

bridge_HPoly. The predicate HPoly is defined twice, in the parts of the library on dimension six and on dimension eight, with the same three fields. The two predicates are equal because each field of one is the same field of the other.

=== STATEMENTS
* HPoly_pyr : If x : I -> E is a homogeneous polytope (E any real vector space), then so is its pyramid, with the vectors (0, 1) for the new name and (x_i, 0) for i in E x R.
  Reader verdict: FAITHFUL
* HPU_pyr : If E is a finite-dimensional real vector space and x : I -> E is homogeneously projectively unique, then so is its pyramid in E x R. It is not assumed that x is a homogeneous polytope.
  Reader verdict: FAITHFUL
* dual_coord : For a linear form H on R x R^d, a real t and u in R^d: H(t, u) = t H(1, 0) + sum over k of H(0, e_k) u_k, where e_k is the k-th unit vector.
  Reader verdict: FAITHFUL
* affine_of_homog : Let I be finite, E a finite-dimensional real vector space of dimension d + 1 and x : I -> E a homogeneous polytope that is homogeneously projectively unique. There is a family v : I -> R^d that is a polytope and is projectively unique.
  Reader verdict: FAITHFUL
* HPoly_equiv : If x : I -> E is a homogeneous polytope and s : I' -> I is a bijection, then x composed with s is a homogeneous polytope.
  Reader verdict: FAITHFUL
* HPU_equiv : If x : I -> E is homogeneously projectively unique and s : I' -> I is a bijection, then x composed with s is homogeneously projectively unique.
  Reader verdict: FAITHFUL
* bridge_HPoly : The two predicates HPoly that the library defines separately (for dimension six and for dimension eight) are equal, for all name types, all real vector spaces and all families.
  Reader verdict: FAITHFUL
-/

/-! # Dim six

An extract: this file holds only the declarations that the theorems of this repository use. -/

section

namespace PU6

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

/-- projective equivalence -/
def ProjEquiv {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) : Prop :=
  ∃ σ : ι ≃ κ, IsProjIso v w σ

/-- a polytope is projectively unique when the projective transformations act transitively on its realizations with labelled
vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for
all `i` -/
def ProjectivelyUnique {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ), IsPolytope w → ∀ σ : ι ≃ κ, IsCombIso v w σ → IsProjIso v w σ

end PU6

end

section

namespace PU6

open Module

/-- homogeneous projective uniqueness (strong form: only one direction of the face correspondence is used) -/
def HPU {ι : Type} {E : Type} [AddCommGroup E] [Module ℝ E] (x : ι → E) : Prop :=
  ∀ (E' : Type) [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E'], finrank ℝ E' = finrank ℝ E →
    ∀ x' : ι → E', (∀ H : Dual ℝ E, (∀ i, 0 ≤ H (x i)) →
      ∃ H' : Dual ℝ E', ∀ i, 0 ≤ H' (x' i) ∧ (H' (x' i) = 0 ↔ H (x i) = 0)) →
    ∃ (g : E ≃ₗ[ℝ] E') (k : ι → ℝ), ∀ i, 0 < k i ∧ x' i = k i • g (x i)

/-- homogeneous polytopes: the vectors span, lie in an open half-space, and each of them is an exposed ray -/
structure HPoly {ι : Type} {E : Type} [AddCommGroup E] [Module ℝ E] (x : ι → E) : Prop where
  span : Submodule.span ℝ (Set.range x) = ⊤
  pos : ∃ l : Dual ℝ E, ∀ i, 0 < l (x i)
  vert : ∀ i, ∃ H : Dual ℝ E, H (x i) = 0 ∧ ∀ j, j ≠ i → 0 < H (x j)

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

variable {K N : ℕ}

section

/-- the pyramid in homogeneous form -/
def pyr {ι E : Type} [AddCommGroup E] [Module ℝ E] (x : ι → E) : Option ι → E × ℝ
  | none => (0, 1)
  | some i => (x i, 0)

theorem HPoly_pyr {ι E : Type} [AddCommGroup E] [Module ℝ E] (x : ι → E) (h : HPoly x) : HPoly (pyr x) := by
  obtain ⟨h1, ⟨l, h2⟩, h3⟩ := h
  constructor
  · rw [eq_top_iff]
    rintro ⟨v, t⟩ _
    have a1 : ((0, 1) : E × ℝ) ∈ Submodule.span ℝ (Set.range (pyr x)) := Submodule.subset_span ⟨none, rfl⟩
    have a2 : ∀ v : E, ((v, 0) : E × ℝ) ∈ Submodule.span ℝ (Set.range (pyr x)) := by
      intro v
      have hv : v ∈ Submodule.span ℝ (Set.range x) := by rw [h1]; trivial
      induction hv using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact Submodule.subset_span ⟨some i, rfl⟩
      | zero => exact Submodule.zero_mem _
      | add y z _ _ hy hz => have := Submodule.add_mem _ hy hz; simpa using this
      | smul k y _ hy => have := Submodule.smul_mem _ k hy; simpa using this
    have e : ((v, t) : E × ℝ) = (v, 0) + t • (0, 1) := by simp
    rw [e]; exact Submodule.add_mem _ (a2 v) (Submodule.smul_mem _ _ a1)
  · refine ⟨l.comp (LinearMap.fst ℝ E ℝ) + LinearMap.snd ℝ E ℝ, ?_⟩
    rintro (_ | i)
    · simp [pyr]
    · simpa [pyr] using h2 i
  · rintro (_ | i)
    · refine ⟨l.comp (LinearMap.fst ℝ E ℝ), by simp [pyr], ?_⟩
      rintro (_ | j) hj
      · exact absurd rfl hj
      · simpa [pyr] using h2 j
    · obtain ⟨H, k1, k2⟩ := h3 i
      refine ⟨H.comp (LinearMap.fst ℝ E ℝ) + LinearMap.snd ℝ E ℝ, by simpa [pyr] using k1, ?_⟩
      rintro (_ | j) hj
      · simp [pyr]
      · have : j ≠ i := fun h => hj (by rw [h])
        simpa [pyr] using k2 j this

theorem HPU_pyr {ι E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (x : ι → E) (h : HPU x) : HPU (pyr x) := by
  intro E' _ _ _ hd x' hF
  have hd' : finrank ℝ E' = finrank ℝ E + 1 := by rw [hd, Module.finrank_prod, Module.finrank_self]
  obtain ⟨T, hT⟩ := hF (LinearMap.snd ℝ E ℝ) (by rintro (_ | i) <;> simp [pyr])
  have T0 : ∀ i, T (x' (some i)) = 0 := fun i => (hT (some i)).2.2 (by simp [pyr])
  have T1 : 0 < T (x' none) := lt_of_le_of_ne (hT none).1 (fun h' => by have := (hT none).2.1 h'.symm; simp [pyr] at this)
  have hs : Function.Surjective T := fun t => ⟨(t / T (x' none)) • x' none, by
    rw [map_smul, smul_eq_mul]; have := T1.ne'; field_simp⟩
  have hk := LinearMap.finrank_range_add_finrank_ker T
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self, hd'] at hk
  obtain ⟨g, k, hg⟩ := h (LinearMap.ker T) (by omega) (fun i => ⟨x' (some i), T0 i⟩) (by
    intro H hH
    obtain ⟨H', h'⟩ := hF (H.comp (LinearMap.fst ℝ E ℝ)) (by
      rintro (_ | i)
      · simp [pyr]
      · simpa [pyr] using hH i)
    refine ⟨H'.comp (LinearMap.ker T).subtype, fun i => ?_⟩
    have := h' (some i)
    simpa [pyr] using this)
  let G : E × ℝ →ₗ[ℝ] E' := ((LinearMap.ker T).subtype.comp g.toLinearMap).coprod (LinearMap.toSpanSingleton ℝ E' (x' none))
  have hG : ∀ v t, G (v, t) = (g v : E') + t • x' none := fun v t => by simp [G]
  have inj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, t⟩ hvt
    rw [hG] at hvt
    have h1 := congrArg T hvt
    rw [map_add, map_smul, map_zero, LinearMap.mem_ker.1 (g v).2, zero_add, smul_eq_mul] at h1
    have ht := (mul_eq_zero.1 h1).resolve_right T1.ne'
    rw [ht, zero_smul, add_zero] at hvt
    have h2 : g v = 0 := Subtype.ext hvt
    rw [LinearEquiv.map_eq_zero_iff] at h2
    rw [h2, ht]; rfl
  have hfr : finrank ℝ (E × ℝ) = finrank ℝ E' := hd.symm
  have sur : Function.Surjective G := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 inj
  refine ⟨LinearEquiv.ofBijective G ⟨inj, sur⟩, fun i => match i with | none => 1 | some i => k i, ?_⟩
  rintro (_ | i)
  · refine ⟨one_pos, ?_⟩
    show x' none = (1 : ℝ) • G (0, 1)
    rw [hG]; simp
  · refine ⟨(hg i).1, ?_⟩
    show x' (some i) = k i • G (x i, 0)
    rw [hG, zero_smul, add_zero]
    have := congrArg Subtype.val (hg i).2
    simpa using this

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

/-- from the homogeneous form to the affine form -/
theorem affine_of_homog {ι : Type} [Fintype ι] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
    (hd : finrank ℝ E = d + 1) (x : ι → E) (hx : HPoly x) (hu : HPU x) :
    ∃ v : ι → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v := by
  obtain ⟨hspan, ⟨l, hl⟩, hvert⟩ := hx
  -- some vector with l e0 = 1
  have hne : ∃ e0 : E, l e0 = 1 := by
    by_cases h : ∃ i : ι, True
    · obtain ⟨i, _⟩ := h
      exact ⟨(1 / l (x i)) • x i, by rw [map_smul, smul_eq_mul]; have := (hl i).ne'; field_simp⟩
    · exfalso
      have hr : Set.range x = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; rintro _ ⟨i, _⟩; exact h ⟨i, trivial⟩
      rw [hr, Submodule.span_empty] at hspan
      have h0 : finrank ℝ (⊤ : Submodule ℝ E) = 0 := by rw [← hspan]; exact finrank_bot ℝ E
      rw [finrank_top, hd] at h0; omega
  obtain ⟨e0, he0⟩ := hne
  have hs : Function.Surjective l := fun t => ⟨t • e0, by rw [map_smul, he0, smul_eq_mul, mul_one]⟩
  have hk := LinearMap.finrank_range_add_finrank_ker l
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self, hd] at hk
  let φ : LinearMap.ker l ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
  let Ψ : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] E := (LinearMap.toSpanSingleton ℝ E e0).coprod ((LinearMap.ker l).subtype.comp φ.symm.toLinearMap)
  have hΨ : ∀ t u, Ψ (t, u) = t • e0 + (φ.symm u : E) := fun t u => by simp [Ψ]
  have hlΨ : ∀ t u, l (Ψ (t, u)) = t := fun t u => by
    rw [hΨ, map_add, map_smul, he0, LinearMap.mem_ker.1 (φ.symm u).2]; simp
  have injΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨t, u⟩ h
    have ht : t = 0 := by rw [← hlΨ t u, h, map_zero]
    rw [hΨ, ht, zero_smul, zero_add] at h
    have h2 : φ.symm u = 0 := Subtype.ext h
    rw [LinearEquiv.map_eq_zero_iff] at h2
    rw [ht, h2]; rfl
  have hfr : finrank ℝ (ℝ × (Fin d → ℝ)) = finrank ℝ E := by
    rw [hd, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]; omega
  have surΨ : Function.Surjective Ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 injΨ
  let Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E := LinearEquiv.ofBijective Ψ ⟨injΨ, surΨ⟩
  have hΘ : ∀ p, l (Θ p) = p.1 := fun p => hlΨ p.1 p.2
  let v : ι → Fin d → ℝ := fun i => (1 / l (x i)) • (Θ.symm (x i)).2
  have hv : ∀ i, ((1, v i) : ℝ × (Fin d → ℝ)) = (1 / l (x i)) • Θ.symm (x i) := by
    intro i
    apply Prod.ext
    · show (1 : ℝ) = 1 / l (x i) * (Θ.symm (x i)).1
      rw [← hΘ, LinearEquiv.apply_symm_apply]; have := (hl i).ne'; field_simp
    · rfl
  have hxv : ∀ i, x i = l (x i) • Θ (1, v i) := by
    intro i
    rw [hv, map_smul, LinearEquiv.apply_symm_apply, smul_smul]
    have := (hl i).ne'
    rw [show l (x i) * (1 / l (x i)) = 1 by field_simp, one_smul]
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · -- affine span
    rw [eq_top_iff]
    intro p _
    have hp : Θ (1, p) ∈ Submodule.span ℝ (Set.range x) := by rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hp
    obtain ⟨m, hm⟩ := hp
    have h1 : ((1, p) : ℝ × (Fin d → ℝ)) = ∑ i, (m i * l (x i)) • ((1, v i) : ℝ × (Fin d → ℝ)) := by
      apply Θ.injective
      rw [← hm, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      nth_rewrite 1 [hxv i]
      rw [map_smul, smul_smul]
    have h2 : ∑ i, m i * l (x i) = 1 := by
      have := congrArg Prod.fst h1
      rw [Prod.fst_sum] at this
      simpa using this.symm
    have h3 : p = ∑ i, (m i * l (x i)) • v i := by
      have := congrArg Prod.snd h1
      rw [Prod.snd_sum] at this
      simpa using this
    rw [h3, ← Finset.affineCombination_eq_linear_combination _ _ _ h2]
    exact affineCombination_mem_affineSpan h2 v
  · -- convex position
    intro s i hi
    by_contra his
    obtain ⟨H, h1, h2⟩ := hvert i
    have hconv : Convex ℝ {p : Fin d → ℝ | 0 < H (Θ (1, p))} := by
      intro p hp q hq a b ha hb hab
      show 0 < H (Θ (1, a • p + b • q))
      have e : ((1, a • p + b • q) : ℝ × (Fin d → ℝ)) = a • (1, p) + b • (1, q) := by
        apply Prod.ext
        · simp [hab]
        · rfl
      rw [e, map_add, map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hp' : 0 < H (Θ (1, p)) := hp
      have hq' : 0 < H (Θ (1, q)) := hq
      rcases ha.lt_or_eq with h | h
      · have := mul_pos h hp'; have := mul_nonneg hb hq'.le; linarith
      · have hb1 : b = 1 := by linarith
        rw [← h, hb1]; linarith
    have hval : ∀ j, H (x j) = l (x j) * H (Θ (1, v j)) := fun j => by
      nth_rewrite 1 [hxv j]; rw [map_smul, smul_eq_mul]
    have hsub : v '' s ⊆ {p : Fin d → ℝ | 0 < H (Θ (1, p))} := by
      rintro _ ⟨j, hj, rfl⟩
      have hji : j ≠ i := fun h => his (h ▸ hj)
      have := h2 j hji
      rw [hval j] at this
      exact (pos_iff_pos_of_mul_pos this).1 (hl j)
    have h3 : 0 < H (Θ (1, v i)) := convexHull_min hsub hconv hi
    have h4 := mul_pos (hl i) h3
    rw [← hval i, h1] at h4
    exact lt_irrefl _ h4
  · -- projective uniqueness
    intro κ _ w hw σ hσ
    have hfr' : finrank ℝ (ℝ × (Fin d → ℝ)) = finrank ℝ E := hfr
    obtain ⟨g, k, hg⟩ := hu (ℝ × (Fin d → ℝ)) hfr' (fun i => (1, w (σ i))) (by
      intro H hH
      have hval : ∀ i, H (x i) = l (x i) * (H (Θ (1, 0)) + ∑ k, H (Θ (0, Pi.single k 1)) * v i k) := by
        intro i
        nth_rewrite 1 [hxv i]
        rw [map_smul, smul_eq_mul]
        have := dual_coord (H.comp Θ.toLinearMap) 1 (v i)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, one_mul] at this
        rw [this]
      have hz : ∀ i, H (x i) = 0 ↔ H (Θ (1, 0)) + ∑ k, H (Θ (0, Pi.single k 1)) * v i k = 0 := fun i => by
        rw [hval i]; simp [(hl i).ne']
      have hface : IsFace v {i | H (x i) = 0} := by
        refine ⟨H (Θ (1, 0)), fun k => H (Θ (0, Pi.single k 1)), fun i => ?_, ?_⟩
        · have h1 := hH i
          rw [hval i] at h1
          exact nonneg_of_mul_nonneg_right h1 (hl i)
        · ext i; exact hz i
      obtain ⟨b, a, h1, h2⟩ := (hσ _).1 hface
      let H' : Dual ℝ (ℝ × (Fin d → ℝ)) :=
        { toFun := fun p => b * p.1 + ∑ k, a k * p.2 k
          map_add' := by intro p q; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
          map_smul' := by
            intro t p
            simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
            congr 1
            · ring
            · apply Finset.sum_congr rfl; intro k _; ring }
      have hH' : ∀ i, H' (1, w (σ i)) = b + ∑ k, a k * w (σ i) k := fun i => by
        show b * 1 + _ = _; rw [mul_one]
      refine ⟨H', fun i => ⟨by rw [hH']; exact h1 _, ?_⟩⟩
      rw [hH']
      constructor
      · intro h
        have : σ i ∈ σ '' {i | H (x i) = 0} := by rw [h2]; exact h
        obtain ⟨j, hj, hji⟩ := this
        rw [← σ.injective hji]; exact hj
      · intro h
        have : σ i ∈ σ '' {i | H (x i) = 0} := ⟨i, h, rfl⟩
        rw [h2] at this; exact this)
    refine ⟨Θ.trans g, fun i => 1 / (k i * l (x i)), fun i => ⟨by have := (hg i).1; have := hl i; positivity, ?_⟩⟩
    have h0 : ((1, w (σ i)) : ℝ × (Fin d → ℝ)) = (k i * l (x i)) • g (Θ (1, v i)) := by
      rw [mul_smul, ← map_smul g, ← hxv i]; exact (hg i).2
    show g (Θ (1, v i)) = (1 / (k i * l (x i))) • ((1, w (σ i)) : ℝ × (Fin d → ℝ))
    rw [h0, smul_smul]
    have h1 := (hg i).1.ne'
    have h2 := (hl i).ne'
    rw [show 1 / (k i * l (x i)) * (k i * l (x i)) = 1 by field_simp, one_smul]

/-- relabelling of the vertices -/
theorem HPoly_equiv {ι ι' E : Type} [AddCommGroup E] [Module ℝ E] (x : ι → E) (s : ι' ≃ ι) (h : HPoly x) : HPoly (x ∘ s) := by
  obtain ⟨h1, ⟨l, h2⟩, h3⟩ := h
  refine ⟨by rw [s.surjective.range_comp, h1], ⟨l, fun i => h2 _⟩, fun i => ?_⟩
  obtain ⟨H, a, b⟩ := h3 (s i)
  exact ⟨H, a, fun j hj => b _ (fun h => hj (s.injective h))⟩

theorem HPU_equiv {ι ι' E : Type} [AddCommGroup E] [Module ℝ E] (x : ι → E) (s : ι' ≃ ι) (h : HPU x) : HPU (x ∘ s) := by
  intro E' _ _ _ hd x' hF
  obtain ⟨g, k, hg⟩ := h E' hd (x' ∘ s.symm) (fun H hH => by
    obtain ⟨H', h'⟩ := hF H (fun i => hH _)
    exact ⟨H', fun i => by have := h' (s.symm i); simpa using this⟩)
  exact ⟨g, k ∘ s, fun i => by have := hg (s i); simpa using this⟩

end

end PU6

end

namespace PU6.Lib

theorem bridge_HPoly : @PU6.HPoly = @PU8.HPoly := by
  funext ι E _ _ x; exact propext ⟨fun h => ⟨h.span, h.pos, h.vert⟩, fun h => ⟨h.span, h.pos, h.vert⟩⟩

end PU6.Lib
