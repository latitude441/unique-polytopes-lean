/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Rational.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Rational.Polytopes

From the forms to the polytope: the dual theorem, over the rational numbers, with pyramids. Main theorem: `RatPU.partB_dual_proved`. The file uses only the definitions of
`Library.Rational.Defs`; it does not use `partA_proved`.

CREDIT. The integer grid, the quadratic functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler,
*Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3.
There the points of the grid are the vertices. Here, as in Section 14 of the paper, the functions are the vertices and the points of the grid are linear forms.
-/

open Module

namespace RatPU

/-! ### Rational real numbers -/

def IsQ (r : ℝ) : Prop := ∃ q : ℚ, r = (q : ℝ)

theorem IsQ.int (n : ℤ) : IsQ (n : ℝ) := ⟨n, by push_cast; rfl⟩
theorem IsQ.add {a b : ℝ} (ha : IsQ a) (hb : IsQ b) : IsQ (a + b) := by
  obtain ⟨p, rfl⟩ := ha; obtain ⟨q, rfl⟩ := hb; exact ⟨p + q, by push_cast; rfl⟩
theorem IsQ.quot {a b : ℝ} (ha : IsQ a) (hb : IsQ b) : IsQ (1 / a * b) := by
  obtain ⟨p, rfl⟩ := ha; obtain ⟨q, rfl⟩ := hb; exact ⟨1 / p * q, by push_cast; rfl⟩

/-! ### The form of an integer point -/

/-- evaluation of a real vector at the integer point `x` -/
def dotF (x : Z5) : Dual ℝ (Fin 5 → ℝ) where
  toFun y := y ⬝ᵥ toR x
  map_add' y z := add_dotProduct y z _
  map_smul' c y := smul_dotProduct c y _

theorem dotF_apply (x : Z5) (y : Fin 5 → ℝ) : dotF x y = y ⬝ᵥ toR x := rfl

theorem dotF_toR (x h : Z5) : dotF x (toR h) = ((h ⬝ᵥ x : ℤ) : ℝ) := by
  rw [dotF_apply]; simp [dotProduct, toR]

/-- a point at which each form of `H` is positive -/
theorem level_exists {X F : Set Z5} {H : Finset Z5} (hD : DualData X F H) : ∃ L : Z5, ∀ h ∈ H, 0 < h ⬝ᵥ L := by
  choose! x hx hp using hD.pos
  refine ⟨∑ h ∈ H, x h, fun h hh => ?_⟩
  rw [dotProduct_sum]
  exact Finset.sum_pos' (fun h' hh' => hD.nonneg h hh _ (hx h' hh')) ⟨h, hh, hp h hh⟩

/-- a point at which one given form of `H` is zero and each other form of `H` is positive -/
theorem expose {X F : Set Z5} {H : Finset Z5} (hD : DualData X F H) (h : Z5) (hh : h ∈ H) :
    ∃ L : Z5, h ⬝ᵥ L = 0 ∧ ∀ h' ∈ H, h' ≠ h → 0 < h' ⬝ᵥ L := by
  have key : ∀ h' ∈ H.erase h, ∃ x ∈ X, h ⬝ᵥ x = 0 ∧ 0 < h' ⬝ᵥ x := by
    intro h' hh'
    obtain ⟨hne, hm⟩ := Finset.mem_erase.1 hh'
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc⟩ := hD.rank h hh (toR h') (fun x hx h0 => by
      have h1 := le_antisymm (hcon x hx h0) (hD.nonneg h' hm x hx)
      rw [← dotF_apply, dotF_toR, h1, Int.cast_zero])
    exact hne (hD.indep h hh h' hm c hc)
  choose! x hx h0 hp using key
  refine ⟨∑ h' ∈ H.erase h, x h', ?_, fun h' hh' hne => ?_⟩
  · rw [dotProduct_sum]; exact Finset.sum_eq_zero h0
  · rw [dotProduct_sum]
    have hm := Finset.mem_erase.2 ⟨hne, hh'⟩
    exact Finset.sum_pos' (fun h'' hh'' => hD.nonneg h' hh' _ (hx h'' hh'')) ⟨h', hm, hp h' hm⟩

theorem homog_poly {X F : Set Z5} {H : Finset Z5} (hD : DualData X F H) : PU6.HPoly (fun h : H => toR h.1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hD.span]; congr 1; ext y; simp
  · obtain ⟨L, hL⟩ := level_exists hD
    exact ⟨dotF L, fun h => by rw [dotF_toR]; exact_mod_cast hL h.1 h.2⟩
  · intro h
    obtain ⟨L, h0, hp⟩ := expose hD h.1 h.2
    refine ⟨dotF L, by rw [dotF_toR, h0, Int.cast_zero], fun j hj => ?_⟩
    rw [dotF_toR]; exact_mod_cast hp j.1 j.2 (fun e => hj (Subtype.ext e))

/-- the homogeneous dual theorem. HAND PROOF. Let `x'` be a labelled family with the same zeros in a space `E'` of dimension 5. Each point `x` of `X` is a
form that is nonnegative on `H`, so it gives a form `G x` on `E'` with the same zeros and signs. The vectors `G x` of the dual space of `E'`, with the
evaluations at `x' f` for `f` in `F`, satisfy the hypothesis of `Rigid`. So `G x = k x • g x`, `k x > 0`, for one linear isomorphism `g`. For `h` in `H` the
form `z ↦ g z (x' h)` is zero at each `x` of `X` at which `h` is zero. By `rank` it is `c h`, and a point of `X` with `h x > 0` gives `c > 0`. The transpose
`A` of `g` is an isomorphism with `A (x' h) = c h`. -/
theorem homog_unique {X F : Set Z5} {H : Finset Z5} (hR : Rigid X F) (hD : DualData X F H) : PU6.HPU (fun h : H => toR h.1) := by
  intro E' _ _ _ hd x' hF
  have h5 : finrank ℝ E' = 5 := by rw [hd, Module.finrank_fin_fun]
  have key : ∀ x : X, ∃ G : Dual ℝ E', ∀ h : H, 0 ≤ G (x' h) ∧ (G (x' h) = 0 ↔ h.1 ⬝ᵥ x.1 = 0) := by
    intro x
    obtain ⟨G, hG⟩ := hF (dotF x.1) (fun h => by rw [dotF_toR]; exact_mod_cast hD.nonneg h.1 h.2 x.1 x.2)
    refine ⟨G, fun h => ⟨(hG h).1, (hG h).2.trans ?_⟩⟩
    rw [dotF_toR]; exact Int.cast_eq_zero
  choose G hG using key
  obtain ⟨g, k, hg⟩ := hR (Dual ℝ E') (by rw [Subspace.dual_finrank_eq, h5]) G
    (fun f => Dual.eval ℝ E' (x' ⟨f.1, hD.sub f.1 f.2⟩)) (fun f x => hG x ⟨f.1, hD.sub f.1 f.2⟩)
  let A : E' →ₗ[ℝ] (Fin 5 → ℝ) := LinearMap.pi (fun i => g (Pi.single i 1))
  have hA : ∀ (e : E') (z : Fin 5 → ℝ), g z e = A e ⬝ᵥ z := by
    intro e z
    have e1 : z = ∑ i, z i • (Pi.single i 1 : Fin 5 → ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have e2 : g z = ∑ i, z i • g (Pi.single i 1) := by
      conv_lhs => rw [e1]
      rw [map_sum]; simp only [map_smul]
    rw [e2]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, dotProduct]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have injA : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    rw [← Module.forall_dual_apply_eq_zero_iff ℝ e]
    intro φ
    obtain ⟨z, rfl⟩ := g.surjective φ
    rw [hA, he, zero_dotProduct]
  have hfr : finrank ℝ E' = finrank ℝ (Fin 5 → ℝ) := hd
  let B : E' ≃ₗ[ℝ] (Fin 5 → ℝ) := LinearEquiv.ofBijective A
    ⟨injA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 injA⟩
  have hc : ∀ h : H, ∃ c : ℝ, 0 < c ∧ A (x' h) = c • toR h.1 := by
    intro h
    have hval : ∀ x : X, G x (x' h) = k x * (A (x' h) ⬝ᵥ toR x.1) := by
      intro x
      rw [(hg x).2, LinearMap.smul_apply, smul_eq_mul, hA]
    obtain ⟨c, hc⟩ := hD.rank h.1 h.2 (A (x' h)) (fun x hx h0 => by
      have h1 := ((hG ⟨x, hx⟩ h).2).2 h0
      rw [hval] at h1
      exact (mul_eq_zero.1 h1).resolve_left (hg ⟨x, hx⟩).1.ne')
    refine ⟨c, ?_, hc⟩
    obtain ⟨x, hx, hp⟩ := hD.pos h.1 h.2
    have h2 : 0 < G ⟨x, hx⟩ (x' h) := lt_of_le_of_ne (hG ⟨x, hx⟩ h).1
      (fun e => hp.ne' (((hG ⟨x, hx⟩ h).2).1 e.symm))
    rw [hval, hc, smul_dotProduct, ← dotF_apply, dotF_toR, smul_eq_mul] at h2
    have h3 := (pos_iff_pos_of_mul_pos h2).1 (hg ⟨x, hx⟩).1
    have h4 : (0 : ℝ) < ((h.1 ⬝ᵥ x : ℤ) : ℝ) := by exact_mod_cast hp
    exact (pos_iff_pos_of_mul_pos h3).2 h4
  choose c hc0 hc1 using hc
  refine ⟨B.symm, c, fun h => ⟨hc0 h, ?_⟩⟩
  apply B.injective
  rw [map_smul, LinearEquiv.apply_symm_apply]
  exact hc1 h

/-! ### Change of coordinates -/

theorem HPoly_map {ι E E₂ : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup E₂] [Module ℝ E₂] (x : ι → E) (e : E ≃ₗ[ℝ] E₂)
    (h : PU6.HPoly x) : PU6.HPoly (fun i => e (x i)) := by
  obtain ⟨h1, ⟨l, h2⟩, h3⟩ := h
  refine ⟨?_, ⟨l.comp e.symm.toLinearMap, fun i => by simpa using h2 i⟩, fun i => ?_⟩
  · have : Set.range (fun i => e (x i)) = e.toLinearMap '' Set.range x := by
      ext y; simp
    rw [this, Submodule.span_image, h1, Submodule.map_top, LinearEquiv.range]
  · obtain ⟨G, a, b⟩ := h3 i
    exact ⟨G.comp e.symm.toLinearMap, by simpa using a, fun j hj => by simpa using b j hj⟩

theorem HPU_map {ι E E₂ : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup E₂] [Module ℝ E₂] (x : ι → E) (e : E ≃ₗ[ℝ] E₂)
    (h : PU6.HPU x) : PU6.HPU (fun i => e (x i)) := by
  intro E' _ _ _ hd x' hF
  obtain ⟨g, k, hg⟩ := h E' (hd.trans e.finrank_eq.symm) x' (fun G hG => by
    obtain ⟨G', h'⟩ := hF (G.comp e.symm.toLinearMap) (fun i => by simpa using hG i)
    exact ⟨G', fun i => by simpa using h' i⟩)
  exact ⟨e.symm.trans g, k, fun i => by simpa using hg i⟩

/-! ### From vectors with positive first coordinate to points -/

/-- the chart `(t, u) ↦ u / t`. The proof is that of `PU6.affine_of_homog` with the identity in place of the chosen chart. -/
theorem affine_direct {ι : Type} [Fintype ι] {d : ℕ} (x : ι → ℝ × (Fin d → ℝ)) (hx : PU6.HPoly x) (hu : PU6.HPU x) (hl : ∀ i, 0 < (x i).1) :
    PU6.IsPolytope (fun i => (1 / (x i).1) • (x i).2) ∧ PU6.ProjectivelyUnique (fun i => (1 / (x i).1) • (x i).2) := by
  obtain ⟨hspan, -, hvert⟩ := hx
  set v : ι → Fin d → ℝ := fun i => (1 / (x i).1) • (x i).2 with hvdef
  have hxv : ∀ i, x i = (x i).1 • ((1, v i) : ℝ × (Fin d → ℝ)) := by
    intro i
    have h0 := (hl i).ne'
    apply Prod.ext
    · simp
    · simp only [hvdef, Prod.smul_snd, smul_smul]
      rw [show (x i).1 * (1 / (x i).1) = 1 by field_simp, one_smul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [eq_top_iff]
    intro p _
    have hp : ((1, p) : ℝ × (Fin d → ℝ)) ∈ Submodule.span ℝ (Set.range x) := by rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hp
    obtain ⟨m, hm⟩ := hp
    have h1 : ((1, p) : ℝ × (Fin d → ℝ)) = ∑ i, (m i * (x i).1) • ((1, v i) : ℝ × (Fin d → ℝ)) := by
      rw [← hm]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_smul, ← hxv i]
    have h2 : ∑ i, m i * (x i).1 = 1 := by
      have := congrArg Prod.fst h1
      rw [Prod.fst_sum] at this
      simpa using this.symm
    have h3 : p = ∑ i, (m i * (x i).1) • v i := by
      have := congrArg Prod.snd h1
      rw [Prod.snd_sum] at this
      simpa using this
    rw [h3, ← Finset.affineCombination_eq_linear_combination _ _ _ h2]
    exact affineCombination_mem_affineSpan h2 v
  · intro s i hi
    by_contra his
    obtain ⟨H, h1, h2⟩ := hvert i
    have hconv : Convex ℝ {p : Fin d → ℝ | 0 < H (1, p)} := by
      intro p hp q hq a b ha hb hab
      show 0 < H (1, a • p + b • q)
      have e : ((1, a • p + b • q) : ℝ × (Fin d → ℝ)) = a • (1, p) + b • (1, q) := by
        apply Prod.ext
        · simp [hab]
        · rfl
      rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hp' : 0 < H (1, p) := hp
      have hq' : 0 < H (1, q) := hq
      rcases ha.lt_or_eq with h | h
      · have := mul_pos h hp'; have := mul_nonneg hb hq'.le; linarith
      · have hb1 : b = 1 := by linarith
        rw [← h, hb1]; linarith
    have hval : ∀ j, H (x j) = (x j).1 * H (1, v j) := fun j => by
      conv_lhs => rw [hxv j]
      rw [map_smul, smul_eq_mul]
    have hsub : v '' s ⊆ {p : Fin d → ℝ | 0 < H (1, p)} := by
      rintro _ ⟨j, hj, rfl⟩
      have hji : j ≠ i := fun h => his (h ▸ hj)
      have := h2 j hji
      rw [hval j] at this
      exact (pos_iff_pos_of_mul_pos this).1 (hl j)
    have h3 : 0 < H (1, v i) := convexHull_min hsub hconv hi
    have h4 := mul_pos (hl i) h3
    rw [← hval i, h1] at h4
    exact lt_irrefl _ h4
  · intro κ _ w hw σ hσ
    obtain ⟨g, k, hg⟩ := hu (ℝ × (Fin d → ℝ)) rfl (fun i => (1, w (σ i))) (by
      intro H hH
      have hval : ∀ i, H (x i) = (x i).1 * (H (1, 0) + ∑ k, H (0, Pi.single k 1) * v i k) := by
        intro i
        conv_lhs => rw [hxv i]
        rw [map_smul, smul_eq_mul, PU6.dual_coord H 1 (v i), one_mul]
      have hz : ∀ i, H (x i) = 0 ↔ H (1, 0) + ∑ k, H (0, Pi.single k 1) * v i k = 0 := fun i => by
        rw [hval i]; simp [(hl i).ne']
      have hface : PU6.IsFace v {i | H (x i) = 0} := by
        refine ⟨H (1, 0), fun k => H (0, Pi.single k 1), fun i => ?_, ?_⟩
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
    refine ⟨g, fun i => 1 / (k i * (x i).1), fun i => ⟨by have := (hg i).1; have := hl i; positivity, ?_⟩⟩
    have h0 : ((1, w (σ i)) : ℝ × (Fin d → ℝ)) = (k i * (x i).1) • g (1, v i) := by
      rw [mul_smul, ← map_smul g, ← hxv i]; exact (hg i).2
    rw [h0, smul_smul]
    have h1 := (hg i).1.ne'
    have h2 := (hl i).ne'
    rw [show 1 / (k i * (x i).1) * (k i * (x i).1) = 1 by field_simp, one_smul]

/-! ### The induction over the dimension -/

/-- `v` rational vectors in `ℝ × ℝ^d` with positive first coordinate that form a projectively unique homogeneous polytope -/
def GoodH (d v : ℕ) : Prop := ∃ x : Fin v → ℝ × (Fin d → ℝ),
  PU6.HPoly x ∧ PU6.HPU x ∧ (∀ i, 0 < (x i).1) ∧ (∀ i, IsQ (x i).1) ∧ ∀ i k, IsQ ((x i).2 k)

theorem GoodH.good {d v : ℕ} (h : GoodH d v) : Good d v := by
  obtain ⟨x, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨a, b⟩ := affine_direct x h1 h2 h3
  exact ⟨_, fun i k => IsQ.quot (h4 i) (h5 i k), a, b⟩

/-- the coordinates of the pyramid: the last coordinate is added to the first one, so the apex has first coordinate 1 -/
def pyrE (d : ℕ) : ((ℝ × (Fin d → ℝ)) × ℝ) ≃ₗ[ℝ] (ℝ × (Fin (d + 1) → ℝ)) where
  toFun p := (p.1.1 + p.2, Fin.cons p.2 p.1.2)
  invFun q := ((q.1 - q.2 0, fun k => q.2 k.succ), q.2 0)
  map_add' p q := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add]; ring
    · funext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp
  map_smul' c p := by
    apply Prod.ext
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
    · funext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp
  left_inv p := by simp
  right_inv q := by
    apply Prod.ext
    · simp
    · funext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp

theorem GoodH.pyramid {d v : ℕ} (h : GoodH d v) : GoodH (d + 1) (v + 1) := by
  obtain ⟨x, h1, h2, h3, h4, h5⟩ := h
  have a1 := PU6.HPoly_equiv _ (finSuccEquiv v) (HPoly_map _ (pyrE d) (PU6.HPoly_pyr x h1))
  have a2 := PU6.HPU_equiv _ (finSuccEquiv v) (HPU_map _ (pyrE d) (PU6.HPU_pyr x h2))
  have b1 : ∀ o : Option (Fin v), 0 < (pyrE d (PU6.pyr x o)).1 := by
    rintro (_ | i)
    · simp [pyrE, PU6.pyr]
    · simpa [pyrE, PU6.pyr] using h3 i
  have b2 : ∀ o : Option (Fin v), IsQ (pyrE d (PU6.pyr x o)).1 := by
    rintro (_ | i)
    · exact ⟨1, by simp [pyrE, PU6.pyr]⟩
    · simpa [pyrE, PU6.pyr] using h4 i
  have b3 : ∀ (o : Option (Fin v)) k, IsQ ((pyrE d (PU6.pyr x o)).2 k) := by
    rintro (_ | i) k
    · refine Fin.cases ?_ (fun k => ?_) k
      · exact ⟨1, by simp [pyrE, PU6.pyr]⟩
      · exact ⟨0, by simp [pyrE, PU6.pyr]⟩
    · refine Fin.cases ?_ (fun k => ?_) k
      · exact ⟨0, by simp [pyrE, PU6.pyr]⟩
      · simpa [pyrE, PU6.pyr] using h5 i k
  exact ⟨_, a1, a2, fun i => b1 _, fun i => b2 _, fun i k => b3 _ k⟩

/-- the coordinates of the section: the level `L`, then all coordinates other than `j` -/
theorem chart_exists (L : Z5) (j : Fin 5) (hj : L j ≠ 0) :
    ∃ e : (Fin 5 → ℝ) ≃ₗ[ℝ] (ℝ × (Fin 4 → ℝ)), ∀ y, e y = (dotF L y, fun k => y (j.succAbove k)) := by
  let T : (Fin 5 → ℝ) →ₗ[ℝ] (ℝ × (Fin 4 → ℝ)) := (dotF L).prod (LinearMap.pi (fun k => LinearMap.proj (j.succAbove k)))
  have hT : ∀ y, T y = (dotF L y, fun k => y (j.succAbove k)) := fun y => rfl
  have inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    rw [hT] at hy
    have h1 : dotF L y = 0 := congrArg Prod.fst hy
    have h2 : ∀ k, y (j.succAbove k) = 0 := fun k => congrFun (congrArg Prod.snd hy) k
    rw [dotF_apply, dotProduct, Fin.sum_univ_succAbove _ j] at h1
    simp only [h2, zero_mul, Finset.sum_const_zero, add_zero] at h1
    have h3 : y j = 0 := (mul_eq_zero.1 h1).resolve_right (by simpa [toR] using hj)
    funext i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · exact h3
    · exact h2 k
  have hfr : finrank ℝ (Fin 5 → ℝ) = finrank ℝ (ℝ × (Fin 4 → ℝ)) := by simp
  exact ⟨LinearEquiv.ofBijective T ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 inj⟩, hT⟩

theorem goodH_four {X F : Set Z5} {H : Finset Z5} (hR : Rigid X F) (hD : DualData X F H) : GoodH 4 H.card := by
  obtain ⟨L, hL⟩ := level_exists hD
  have hj : ∃ j, L j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hL0 : L = 0 := funext hcon
    have hH : H = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro h hh
      have := hL h hh
      rw [hL0, dotProduct_zero] at this
      exact lt_irrefl _ this
    have hs := hD.span
    rw [hH, Finset.coe_empty, Set.image_empty, Submodule.span_empty] at hs
    exact bot_ne_top hs
  obtain ⟨j, hj⟩ := hj
  obtain ⟨e, he⟩ := chart_exists L j hj
  have a1 := PU6.HPoly_equiv _ H.equivFin.symm (HPoly_map _ e (homog_poly hD))
  have a2 := PU6.HPU_equiv _ H.equivFin.symm (HPU_map _ e (homog_unique hR hD))
  refine ⟨_, a1, a2, fun i => ?_, fun i => ?_, fun i k => ?_⟩
  · simp only [Function.comp_apply, he, dotF_toR]
    exact_mod_cast hL _ (H.equivFin.symm i).2
  · simp only [Function.comp_apply, he, dotF_toR]
    exact IsQ.int _
  · simp only [Function.comp_apply, he]
    exact IsQ.int _

/-- The dual theorem (the polytope and the second half of the uniqueness in Theorem 14.3), rational, with `d - 4` pyramids.

SOURCE. Step 1 of the proof of Theorem 14.3 (the polytope) and the end of its Step 2 (the vertices from the forms).

HAND PROOF. (1) `homog_poly`, `homog_unique`: the forms of `H`, as vectors of `ℝ^5`, are the vertex rays of a cone over a polytope, and this cone is unique up to a
linear map and positive factors. The hand proof of the second part is at `homog_unique`. For the first part: `span` says that the vectors span. For each `h`
choose a point of `X` at which `h` is positive; the sum `L` of these points is a level that is positive on `H`. For `h' ≠ h` there is a point of `X` with `h = 0` and
`h' > 0`: if not, `rank` makes `h'` a multiple of `h`, against `indep`; the sum of these points over all `h' ≠ h` exposes the ray `h`. (2) `chart_exists`: `L` is an
integer vector that is not zero, say `L j ≠ 0`. The map `y ↦ (L y, the coordinates of y other than j)` is an isomorphism, and it carries integer vectors to integer
vectors. (3) `affine_direct`: the points `u / t` of the vectors `(t, u)`, `t > 0`, are the vertices of a projectively unique polytope, and they are rational. (4)
`GoodH.pyramid`: one pyramid adds one dimension and one vertex; in the coordinates of `pyrE` the first coordinate of each vector stays positive and all
coordinates stay rational. Use (4) `d - 4` times before (3).

FIDELITY. `Good d v` says: there are `v` points of `ℝ^d` with rational coordinates that are the vertices of a polytope of dimension `d`
(`PU6.IsPolytope`), and this polytope is projectively unique among all real polytopes (`PU6.ProjectivelyUnique`). The two hypotheses are `Rigid X F` (`partA_proved` gives
it) and `DualData X F H` (`has_all` gives it). `X` can be infinite. No other hypothesis is used. -/
theorem partB_dual_proved (X F : Set Z5) (H : Finset Z5) (hR : Rigid X F) (hD : DualData X F H) (d : ℕ) (hd : 4 ≤ d) :
    Good d (H.card + (d - 4)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_sub_cancel_left]
  have key : ∀ k, GoodH (4 + k) (H.card + k) := by
    intro k
    induction k with
    | zero => exact goodH_four hR hD
    | succ k ih => exact ih.pyramid
  exact (key k).good

end RatPU
