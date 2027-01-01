/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LinearBound.Stability
public import Library.Polar.Gen
public import Library.LinearBound.GeneralDirection

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A solution of the linear system is a line of realizations, and the count of the unknowns

=== HAND PROOF
(line) (h_F + e b_F)(x_i + e y_i) = 0 on the incident pairs, for every number e: the terms with e^1 and e^2 are the two hypotheses. For small e the first coordinate of x_i + e y_i is not 0, so the points can be scaled to (1, w_i(e)). `move'` (stability and projective uniqueness)
gives g for all e near 0. Take one of them with e != 0. No derivative, no limit and no manifold is used.
(count) Let X have dimension m + 1, let the x_i span X, let h_F be determined up to a factor by its zeros x_i, i in R(F). Take the general vector d of `lin_of_map`. Unknowns: s_i (one for each i) and b_F with b_F(d) = 0 (m numbers for each F). Equations: b_F(x_i) + s_i h_F(d) = 0, one for each pair.
A solution with s = 0 has b_F = c h_F, and b_F(d) = 0 with h_F(d) != 0 gives b_F = 0. So the solution is determined by s. By `line` and `lin_of_map` e s_i = f(x_i) for a form f, so s is in a space of dimension at most m + 1. So n + m f <= (number of pairs) + (m + 1). QED.

=== STATEMENTS
* line : Let v list the vertices of a projectively unique d-polytope, x_i = (1, v_i), and let h_F be a linear form for each facet F, >= 0 at all x_i and 0 at x_i exactly for i on F. Let vectors y_i and linear forms b_F be given with b_F(x_i) + h_F(y_i) = 0 and b_F(y_i) = 0 whenever i is on F. Then there are a number e != 0, a linear isomorphism g and numbers k_i != 0 with g x_i = k_i (x_i + e y_i) for all i.
* count_of_move : Let n vectors x_i, none 0 and no two proportional, span a space of dimension m + 1, m >= 2, and let f linear forms h_F, not 0, be given, each with a set R(F) of indices such that a form that is 0 at all x_i, i in R(F), is a multiple of h_F. Let n be different from m + 2, or let there be a relation of the x_i, not all of its coefficients 0, with a coefficient 0. Assume: for each vector D with h_F(D) != 0 for all F, and for all numbers s_i and forms b_F with b_F(D) = 0 and b_F(x_i) + s_i h_F(D) = 0 for i in R(F), there are a number e != 0 and a linear map g with g x_i = k_i (x_i + e s_i D), k_i != 0. Then n + m f <= (number of the pairs (F, i) with i in R(F)) + (m + 1).
* ker_bound : if the solutions q of Λ q = 0 are determined by π q, and π q is in the image of J, then dim V <= dim W + dim D
* finrank_kerEval : the forms that vanish at a vector that is not 0 have codimension 1
* exists_param : a subspace of dimension m has m free parameters

=== FIDELITY
`IsPolytope`, `ProjectivelyUnique`, `Fct`, `hom` are those of `Library/FinitelyManyFacets/Main.lean`. Projective uniqueness is used for the identity labelling and for one realization near v only.
-/

open Module Filter Topology

namespace PT4.LinB
open PT4Fin PT4Stab

/-! ## 1. A line of exact realizations gives a linear map -/

/-- Let the points x_i + e y_i and the forms h_F + e b_F have all products 0 on the incident pairs, for every number e. If the polytope is projectively unique, then for one number e != 0 there is
a linear isomorphism that carries each x_i to a multiple of x_i + e y_i. -/
theorem line {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hU : ProjectivelyUnique v) (h : Fct v → Dual ℝ (Eh d))
    (h1 : ∀ F i, 0 ≤ h F (hom v i)) (h2 : ∀ F i, h F (hom v i) = 0 ↔ i ∈ F.1) (y : ι → Eh d) (b : Fct v → Dual ℝ (Eh d))
    (h3 : ∀ F, ∀ i ∈ F.1, b F (hom v i) + h F (y i) = 0) (h4 : ∀ F, ∀ i ∈ F.1, b F (y i) = 0) :
    ∃ e : ℝ, e ≠ 0 ∧ ∃ (g : Eh d ≃ₗ[ℝ] Eh d) (k : ι → ℝ), ∀ i, k i ≠ 0 ∧ g (hom v i) = k i • (hom v i + e • y i) := by
  classical
  let S : Set ℝ := {e | ∀ i, 1 + e * (y i).1 ≠ 0}
  have hS : IsOpen S := by
    have : S = ⋂ i, {e : ℝ | 1 + e * (y i).1 ≠ 0} := by ext e; simp [S]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (by fun_prop) continuous_const
  let y₀ : S := ⟨0, fun i => by simp⟩
  let w : S → ι → Fin d → ℝ := fun e i => (1 + e.1 * (y i).1)⁻¹ • (v i + e.1 • (y i).2)
  have hw : ∀ (e : S) i, ((1, w e i) : Eh d) = (1 + e.1 * (y i).1)⁻¹ • (hom v i + e.1 • y i) := by
    intro e i
    apply Prod.ext
    · show (1 : ℝ) = (1 + e.1 * (y i).1)⁻¹ * (1 + e.1 * (y i).1)
      exact (inv_mul_cancel₀ (e.2 i)).symm
    · rfl
  have hwc : Continuous w := by
    refine continuous_pi fun i => ?_
    show Continuous fun e : S => (1 + e.1 * (y i).1)⁻¹ • (v i + e.1 • (y i).2)
    have c1 : Continuous fun e : S => 1 + e.1 * (y i).1 := by fun_prop
    have c2 : Continuous fun e : S => v i + e.1 • (y i).2 := by fun_prop
    exact (c1.inv₀ fun e => e.2 i).smul c2
  have key := move' y₀ v hv hU h h1 (fun F => by ext i; exact (h2 F i).symm) w hwc
    (by funext i; show (1 + (0 : ℝ) * (y i).1)⁻¹ • (v i + (0 : ℝ) • (y i).2) = v i; simp)
    (fun F e => h F + e.1 • b F)
    (fun F _ => by
      show Continuous fun p : S × (Fin d → ℝ) => h F (1, p.2) + p.1.1 • b F (1, p.2)
      exact ((cont_form (h F)).comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul ((cont_form (b F)).comp continuous_snd)))
    (fun F _ => by show h F + (0 : ℝ) • b F = h F; simp)
    (fun F _ e i hi => by
      rw [hw, map_smul]
      have : (h F + e.1 • b F) (hom v i + e.1 • y i) = 0 := by
        have a1 := h3 F i hi
        have a2 := h4 F i hi
        have a3 := (h2 F i).2 hi
        rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_add, map_smul, map_smul, a2, a3]
        simp only [smul_eq_mul]
        linear_combination e.1 * a1
      rw [this, smul_zero])
  have key2 : ∀ᶠ e in 𝓝 (0 : ℝ), ∃ q : S, q.1 = e ∧ ∃ (g : Eh d ≃ₗ[ℝ] Eh d) (k : ι → ℝ), ∀ j, 0 < k j ∧ g (1, v j) = k j • ((1, w q j) : Eh d) := by
    have e1 : map (Subtype.val : S → ℝ) (𝓝 y₀) = 𝓝 (0 : ℝ) := hS.isOpenEmbedding_subtypeVal.map_nhds_eq y₀
    rw [← e1, eventually_map]
    exact key.mono fun q hq => ⟨q, rfl, hq⟩
  obtain ⟨e, ⟨q, hq, g, k, hg⟩, he⟩ := ((key2.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  refine ⟨e, he, g, fun i => k i * (1 + e * (y i).1)⁻¹, fun i => ⟨mul_ne_zero (hg i).1.ne' (inv_ne_zero (by rw [← hq]; exact q.2 i)), ?_⟩⟩
  rw [show hom v i = (1, v i) from rfl, (hg i).2, hw, smul_smul, hq]

/-! ## 2. The count -/

/-- if the solutions q of Λ q = 0 are determined by π q, and π q is in the image of J, then dim V <= dim W + dim D -/
theorem ker_bound {V W U D : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D] (Λ : V →ₗ[ℝ] W) (π : V →ₗ[ℝ] U) (J : D →ₗ[ℝ] U)
    (h1 : ∀ q, Λ q = 0 → π q = 0 → q = 0) (h2 : ∀ q, Λ q = 0 → ∃ f, J f = π q) : finrank ℝ V ≤ finrank ℝ W + finrank ℝ D := by
  have e1 := LinearMap.finrank_range_add_finrank_ker Λ
  have e2 := Submodule.finrank_le (LinearMap.range Λ)
  let ρ : LinearMap.ker Λ →ₗ[ℝ] U := π.comp (LinearMap.ker Λ).subtype
  have hinj : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    exact Subtype.ext (h1 q.1 (LinearMap.mem_ker.1 q.2) hq)
  have hsub : LinearMap.range ρ ≤ LinearMap.range J := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨f, hf⟩ := h2 q.1 (LinearMap.mem_ker.1 q.2)
    exact ⟨f, hf⟩
  have e3 := LinearMap.finrank_range_of_inj hinj
  have e4 := Submodule.finrank_mono hsub
  have e5 := LinearMap.finrank_range_le J
  omega

/-- the forms that vanish at a vector d != 0 have codimension 1 -/
theorem finrank_kerEval {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] (m : ℕ) (hm : finrank ℝ X = m + 1) (d : X) (hd : d ≠ 0) :
    finrank ℝ (LinearMap.ker (Dual.eval ℝ X d)) = m := by
  have hsur : LinearMap.range (Dual.eval ℝ X d) = ⊤ := by
    rw [LinearMap.range_eq_top]
    refine LinearMap.surjective fun h' => hd ?_
    exact (Module.forall_dual_apply_eq_zero_iff ℝ d).1 fun g => by
      have : Dual.eval ℝ X d g = 0 := by rw [h']; rfl
      exact this
  have := LinearMap.finrank_range_add_finrank_ker (Dual.eval ℝ X d)
  rw [hsur, finrank_top, finrank_self, Subspace.dual_finrank_eq, hm] at this
  omega

/-- a subspace of dimension m has m free parameters -/
theorem exists_param {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (K : Submodule ℝ E) (m : ℕ) (hK : finrank ℝ K = m) :
    ∃ j : (Fin m → ℝ) →ₗ[ℝ] E, Function.Injective j ∧ ∀ q, j q ∈ K := by
  let e : (Fin m → ℝ) ≃ₗ[ℝ] K := LinearEquiv.ofFinrankEq _ _ (by rw [hK, Module.finrank_fin_fun])
  exact ⟨K.subtype.comp e.toLinearMap, K.subtype_injective.comp e.injective, fun q => (e q).2⟩

/-- **The count.** Vectors x_i that span X, dim X = m + 1, and forms h_F, each determined up to a factor by its zeros x_i, i in R F. Suppose that for each general vector d and each solution (s, b) of the
linear equations b_F(x_i) + s_i h_F(d) = 0, b_F(d) = 0 there are a number e != 0 and a linear map g with g x_i = k_i (x_i + e s_i d), k_i != 0. Then the number of pairs is at least #ι + m #Φ - (m+1). -/
theorem count_of_move {ι Φ X : Type} [Fintype ι] [Fintype Φ] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] (x : ι → X) (h : Φ → Dual ℝ X) (R : Φ → Set ι)
    (hs : Submodule.span ℝ (Set.range x) = ⊤) (h0 : ∀ i, x i ≠ 0) (h2 : ∀ i j, i ≠ j → ∀ c : ℝ, x j ≠ c • x i) (m : ℕ) (hm : finrank ℝ X = m + 1) (hm2 : 2 ≤ m)
    (hN : Fintype.card ι ≠ m + 2 ∨ ∃ l : ι → ℝ, (∃ i, l i ≠ 0) ∧ (∃ i, l i = 0) ∧ ∑ i, l i • x i = 0)
    (hh : ∀ F, h F ≠ 0) (hu : ∀ F (b : Dual ℝ X), (∀ i ∈ R F, b (x i) = 0) → ∃ c : ℝ, b = c • h F)
    (mv : ∀ (d : X) (s : ι → ℝ) (b : Φ → Dual ℝ X), (∀ F, h F d ≠ 0) → (∀ F, b F d = 0) → (∀ F, ∀ i ∈ R F, b F (x i) + s i * h F d = 0) →
      ∃ (e : ℝ) (g : X →ₗ[ℝ] X) (k : ι → ℝ), e ≠ 0 ∧ ∀ i, k i ≠ 0 ∧ g (x i) = k i • (x i + (e * s i) • d)) :
    Fintype.card ι + m * Fintype.card Φ ≤ Nat.card {p : Φ × ι // p.2 ∈ R p.1} + (m + 1) := by
  classical
  obtain ⟨d, hd0, hd, hlin⟩ := lin_of_map x hs h0 h2 (by omega) (by rw [hm]; exact hN) h
  have hd' : ∀ F, h F d ≠ 0 := fun F => hd F (hh F)
  obtain ⟨K, hK, hKd⟩ : ∃ K : Submodule ℝ (Dual ℝ X), finrank ℝ K = m ∧ ∀ g ∈ K, g d = 0 := ⟨_, finrank_kerEval m hm d hd0, fun g hg => LinearMap.mem_ker.1 hg⟩
  obtain ⟨j, hj, hjK⟩ := exists_param K m hK
  have : Fintype {p : Φ × ι // p.2 ∈ R p.1} := Fintype.ofFinite _
  let Λ : ((ι → ℝ) × (Φ → Fin m → ℝ)) →ₗ[ℝ] ({p : Φ × ι // p.2 ∈ R p.1} → ℝ) := LinearMap.pi fun p =>
    (Dual.eval ℝ X (x p.1.2)).comp (j.comp ((LinearMap.proj p.1.1).comp (LinearMap.snd ℝ (ι → ℝ) (Φ → Fin m → ℝ)))) +
      (h p.1.1 d) • ((LinearMap.proj p.1.2).comp (LinearMap.fst ℝ (ι → ℝ) (Φ → Fin m → ℝ)))
  have hΛ : ∀ q : (ι → ℝ) × (Φ → Fin m → ℝ), Λ q = 0 → ∀ F, ∀ i ∈ R F, j (q.2 F) (x i) + q.1 i * h F d = 0 := by
    intro q hq F i hi
    have h3 : j (q.2 F) (x i) + h F d * q.1 i = 0 := congrFun hq ⟨(F, i), hi⟩
    rwa [mul_comm] at h3
  let J : Dual ℝ X →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => Dual.eval ℝ X (x i)
  have key := ker_bound Λ (LinearMap.fst ℝ (ι → ℝ) (Φ → Fin m → ℝ)) J
    (fun q hq hq1 => by
      have hq1 : q.1 = 0 := hq1
      refine Prod.ext hq1 (funext fun F => hj ?_)
      obtain ⟨c, hc⟩ := hu F (j (q.2 F)) fun i hi => by
        have := hΛ q hq F i hi
        rwa [hq1, Pi.zero_apply, zero_mul, add_zero] at this
      have h5 : j (q.2 F) d = 0 := hKd _ (hjK _)
      rw [hc, LinearMap.smul_apply, smul_eq_mul] at h5
      rw [hc, (mul_eq_zero.1 h5).resolve_right (hd' F), zero_smul]
      exact (map_zero j).symm)
    (fun q hq => by
      obtain ⟨e, g, k, he, hg⟩ := mv d q.1 (fun F => j (q.2 F)) hd' (fun F => hKd _ (hjK _)) (hΛ q hq)
      obtain ⟨f, hf⟩ := hlin g k (fun i => e * q.1 i) hg
      refine ⟨e⁻¹ • f, funext fun i => ?_⟩
      show e⁻¹ * f (x i) = q.1 i
      rw [hf i, ← mul_assoc, inv_mul_cancel₀ he, one_mul])
  have hV : finrank ℝ ((ι → ℝ) × (Φ → Fin m → ℝ)) = Fintype.card ι + Fintype.card Φ * m := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype]
    simp
  rw [hV, Module.finrank_fintype_fun_eq_card, Subspace.dual_finrank_eq, hm] at key
  rw [Nat.card_eq_fintype_card, Nat.mul_comm]
  exact key

end PT4.LinB

