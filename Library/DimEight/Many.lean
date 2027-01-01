/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DimEight.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. A family v : I -> R^d is a d-polytope (IsPolytope) if its points are in convex position and their affine span is R^d. A face is a set of indices where an affine inequality b + a . y >= 0 that is valid on all v_i is tight. CombEquiv v w: some bijection of the indices carries faces to faces in both directions. ProjectivelyUnique v: for each polytope w and each such bijection sigma there are an invertible linear map g of R x R^d and numbers k_i > 0 with g(1, v_i) = k_i (1, w_(sigma i)). For a family x of vectors of a real vector space E, HPoly x says that the x_i span E, that some linear form is positive on all of them, and that for each i a linear form is 0 at x_i and positive at all other x_j. HPU x says: if x' is a family with the same index set in a finite-dimensional space E' of the same dimension, such that for each linear form H that is nonnegative on all x_i there is a linear form H' that is nonnegative on all x'_i with the same zeros, then there are a linear isomorphism g and k_i > 0 with x'_i = k_i g(x_i).

affine_of_homog'. Take a linear form l with l(x_i) > 0 for all i. If I is not empty, some multiple e_0 of an x_i has l(e_0) = 1. If I were empty, the span would be 0, but dim E = d + 1 >= 1. So the kernel of l has dimension d. Choose an isomorphism of the kernel with R^d and let Theta(t, u) = t e_0 + u. This is an isomorphism R x R^d -> E with l(Theta(t, u)) = t. Put t_i = l(x_i) > 0 and let v_i be the second component of Theta^(-1)(x_i / t_i). Then x_i = t_i Theta(1, v_i).
Affine span: let p be in R^d. The vector Theta(1, p) is a combination sum m_i x_i, so (1, p) = sum m_i t_i (1, v_i). Hence sum m_i t_i = 1 and p = sum m_i t_i v_i is an affine combination of the points.
Convex position: let v_i be in the convex hull of the v_j with j in a set s that does not contain i. Take H with H(x_i) = 0 and H(x_j) > 0 for j not i. The set of the p with H(Theta(1, p)) > 0 is convex and contains all v_j with j in s, so it contains v_i. This contradicts H(x_i) = 0.
Projective uniqueness: let w be a polytope and sigma an isomorphism of the face lattices from v to w. For a linear form H that is nonnegative on the x_i, the function p -> H(Theta(1, p)) is affine and nonnegative on the v_i, and its zero set is a face. So the image under sigma is a face of w, which gives a linear form H' on R x R^d that is nonnegative at the vectors (1, w_(sigma i)) with the same zeros. By HPU there are an isomorphism g and k_i > 0 with (1, w_(sigma i)) = k_i g(x_i) = k_i t_i g(Theta(1, v_i)). So the map g composed with Theta and the factors 1 / (k_i t_i) show the claim.

CombEquiv.refl, CombEquiv.symm, CombEquiv.trans. The identity, the inverse bijection and the composition carry faces to faces in both directions.

classes. The relation R is an equivalence relation. Choose one representative f(a) in the class of each a. Each value of f is taken at most B times, since all these a are in the class of the value. So |A| <= B |f(A)|, and K B <= |A| gives K <= |f(A)|. Take K different representatives. If two of them are related, they are representatives of one class, so they are equal.

nonprop. Suppose that a and b are different. Take a linear form H with H(x_a) = 0 and H(x_j) > 0 for all j not equal to a. Then s x_a = t x_b gives 0 = t H(x_b) > 0, a contradiction.

=== STATEMENTS
* affine_of_homog' : Let I be a finite index set, E a finite-dimensional real vector space of dimension d + 1, and x : I -> E a family with HPoly x and HPU x. Then there are a family v : I -> R^d, a linear isomorphism Theta : R x R^d -> E and real numbers t_i with t_i > 0 and x_i = t_i Theta(1, v_i) for all i, such that v is a d-polytope (IsPolytope) and v is projectively unique (ProjectivelyUnique).
  Reader verdict: FAITHFUL
* CombEquiv.refl : For every index set I, every d and every family v : I -> R^d (no assumption on v), CombEquiv v v.
  Reader verdict: FAITHFUL
* CombEquiv.symm : For families v : I -> R^d and w : J -> R^d: if CombEquiv v w, then CombEquiv w v.
  Reader verdict: FAITHFUL
* CombEquiv.trans : For families v : I -> R^d, w : J -> R^d and u : L -> R^d: if CombEquiv v w and CombEquiv w u, then CombEquiv v u.
  Reader verdict: FAITHFUL
* classes : Let A be a finite set and R a relation on A that is reflexive, symmetric and transitive (three hypotheses). Let B > 0 be a natural number such that for each a in A the set of the b with R a b has at most B elements, and let K be a natural number with K B <= |A|. Then there is a map phi : {0,...,K-1} -> A such that R (phi t) (phi t') is false for all t, t' with t not equal to t'.
  Reader verdict: FAITHFUL
* nonprop : Let x : I -> E be a family with HPoly x in a real vector space E, let a, b be indices and s > 0, t > 0 real numbers with s x_a = t x_b. Then a = b.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

namespace PU8M

open Module PU8

/-- from the homogeneous form to the affine form, with the transition map -/
theorem affine_of_homog' {ι : Type} [Fintype ι] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
    (hd : finrank ℝ E = d + 1) (x : ι → E) (hx : HPoly x) (hu : HPU x) :
    ∃ (v : ι → Fin d → ℝ) (Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E) (t : ι → ℝ), (∀ i, 0 < t i ∧ x i = t i • Θ (1, v i)) ∧
      IsPolytope v ∧ ProjectivelyUnique v := by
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
  refine ⟨v, Θ, fun i => l (x i), fun i => ⟨hl i, hxv i⟩, ⟨?_, ?_⟩, ?_⟩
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

end PU8M

namespace PU8M

open Module PU8

/-! ### Combinatorial equivalence is an equivalence relation -/
theorem CombEquiv.refl {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : CombEquiv v v := ⟨Equiv.refl _, fun Z => by simp⟩

theorem CombEquiv.symm {ι κ : Type} {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} (h : CombEquiv v w) : CombEquiv w v := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.symm, fun Z => ?_⟩
  rw [hσ (σ.symm '' Z), ← Set.image_comp]; simp

theorem CombEquiv.trans {ι κ μ : Type} {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} {u : μ → Fin d → ℝ} (h : CombEquiv v w) (h' : CombEquiv w u) :
    CombEquiv v u := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := h'
  refine ⟨σ.trans τ, fun Z => ?_⟩
  rw [hσ Z, hτ, ← Set.image_comp]; rfl

/-- a finite set with classes of size at most B has at least (size)/B classes -/
theorem classes {α : Type} [Fintype α] (R : α → α → Prop) (h1 : ∀ a, R a a) (h2 : ∀ a b, R a b → R b a) (h3 : ∀ a b c, R a b → R b c → R a c)
    (B : ℕ) (hB : 0 < B) (hc : ∀ a, Nat.card {b // R a b} ≤ B) (K : ℕ) (hK : K * B ≤ Fintype.card α) :
    ∃ φ : Fin K → α, ∀ t t', t ≠ t' → ¬ R (φ t) (φ t') := by
  classical
  let S : Setoid α := ⟨R, h1, fun {a b} => h2 a b, fun {a b c} => h3 a b c⟩
  let f : α → α := fun a => (Quotient.mk S a).out
  have hf : ∀ a, R (f a) a := fun a => Quotient.exact (Quotient.out_eq (Quotient.mk S a))
  have hf' : ∀ a b, R a b → f a = f b := fun a b h => by
    show (Quotient.mk S a).out = (Quotient.mk S b).out
    rw [Quotient.sound (s := S) h]
  have h4 := Finset.card_le_mul_card_image (f := f) (Finset.univ : Finset α) B (fun a _ => by
    refine le_trans ?_ (hc a)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_le_card
    intro b hb
    rw [Finset.mem_filter] at hb ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have := hf b
    rwa [hb.2] at this)
  rw [Finset.card_univ] at h4
  have h5 : K ≤ (Finset.univ.image f).card := by
    have : K * B ≤ (Finset.univ.image f).card * B := (hK.trans h4).trans (le_of_eq (mul_comm _ _))
    exact Nat.le_of_mul_le_mul_right this hB
  have h6 : Fintype.card (Fin K) ≤ Fintype.card (Finset.univ.image f) := by rw [Fintype.card_fin, Fintype.card_coe]; exact h5
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le h6
  refine ⟨fun t => (φ t : α), fun t t' hne hR => hne (φ.injective (Subtype.ext ?_))⟩
  obtain ⟨a, _, ha⟩ := Finset.mem_image.1 (φ t).2
  obtain ⟨b, _, hb⟩ := Finset.mem_image.1 (φ t').2
  dsimp only at hR
  rw [← ha, ← hb] at hR ⊢
  have r1 := h2 _ _ (hf a)
  exact hf' a b (h3 _ _ _ r1 (h3 _ _ _ hR (hf b)))

/-- the vectors of a homogeneous polytope lie on different rays -/
theorem nonprop {ι E : Type} [AddCommGroup E] [Module ℝ E] {x : ι → E} (h : HPoly x) (a b : ι) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (e : s • x a = t • x b) : a = b := by
  obtain ⟨H, h1, h2⟩ := h.vert a
  by_contra hne
  have := congrArg H e
  rw [map_smul, map_smul, h1, smul_zero, smul_eq_mul] at this
  have h3 := mul_pos ht (h2 b (fun h => hne h.symm))
  linarith

end PU8M
