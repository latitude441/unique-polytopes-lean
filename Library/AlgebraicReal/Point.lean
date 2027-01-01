/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Near real points, algebraic points: if finitely many integer polynomials have given signs (= 0 or > 0) at a real point x, there is a point y with real algebraic coordinates at which they have the same signs.
(1) One step. Let L be a subfield of R that contains each real number which is algebraic over L, let t be a real number, and let the x_i be algebraic over L(t). Claim: there is a point y in L^N with the same signs. If t is in L, then x is in L^N. Else t is transcendental over L. Take an ultrafilter U on L that converges to t, and the ultrapower L* = L^L/U, a field. "g has the standard part z" means: g is the class of a function L -> L that tends to z along U. The class tau of the identity has the standard part t, and it is transcendental over L, because a polynomial over L with infinitely many zeros is 0. So there is a homomorphism s0 : L(t) -> L* with t -> tau. The numbers z for which s0(z) has the standard part z form a field that contains L and t, so all z in L(t) are such numbers.
(2) Let theta be a primitive element of L(t)(x_1, .., x_N), m its minimal polynomial. m has a simple zero at theta, so it changes its sign there. The polynomials m_s, whose coefficients are the functions for s0(coefficients of m), converge to m. So for s near t they have a zero r(s) near theta (take the zero nearest to theta), and r(s) is in L. The class of r is a zero of s0(m), so s0 extends to a homomorphism s1 : L(t)(theta) -> L*, theta -> [r]. As before, s1(z) has the standard part z for each z.
(3) Let f_i be functions for s1(x_i). If P(x) = 0, then P(f_i(s)) = 0 for U-almost all s. If P(x) > 0, then P(f_i(s)) > 0 for U-almost all s, because it converges to P(x). Finitely many conditions: one s is good for all.
(4) Induction on the number of generators of the field of x: L is the set of all real numbers algebraic over the field of the other generators.

Notes on the statements. Plain statement; "algebraic" is IsAlgebraic over Q. No cited theorem beyond Mathlib, no table.

=== STATEMENTS
* St, root_near, alg_step, alg_mono, alg_point : Let x be a point of R^N, N a finite set, and let S be a finite set of polynomials in N variables with integer coefficients. There is a point y of R^N, all coordinates algebraic over Q, such that for each P in S: if P(x) = 0 then P(y) = 0, and if P(x) > 0 then P(y) > 0.
* st_adjoin : a homomorphism of F(a) that respects standard parts on F and at a respects them everywhere
-/

/-! # Algebraic real: point

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Filter Topology Polynomial IntermediateField

namespace PT4.Face

/-- value of an integer polynomial -/
noncomputable def ev {N A : Type} [CommRing A] (x : N → A) (P : MvPolynomial N ℤ) : A := MvPolynomial.eval₂ (Int.castRingHom A) x P

theorem ev_hom {N A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : N → A) (P : MvPolynomial N ℤ) : φ (ev x P) = ev (fun i => φ (x i)) P := by
  unfold ev
  rw [MvPolynomial.eval₂_comp_left, RingHom.ext_int (φ.comp (Int.castRingHom A)) (Int.castRingHom B)]
  rfl

theorem ev_cont {N : Type} (P : MvPolynomial N ℤ) : Continuous fun x : N → ℝ => ev x P := by
  unfold ev
  simp only [MvPolynomial.eval₂_eq_eval_map]
  exact MvPolynomial.continuous_eval _

/-- a simple zero moves continuously -/
theorem root_near {α : Type} {F : Filter α} {p : ℝ → ℝ} {p' θ : ℝ} (h0 : p θ = 0) (h1 : HasDerivAt p p' θ) (h2 : p' ≠ 0)
    (q : α → ℝ → ℝ) (hq : ∀ s, Continuous (q s)) (hc : ∀ a, Tendsto (fun s => q s a) F (𝓝 (p a))) :
    ∃ r : α → ℝ, (∀ᶠ s in F, q s (r s) = 0) ∧ Tendsto r F (𝓝 θ) := by
  classical
  have near : ∀ s, ∃ r, ∀ z, q s z = 0 → q s r = 0 ∧ |r - θ| ≤ |z - θ| := by
    intro s
    by_cases h : ∃ z, q s z = 0
    · have hcl : IsClosed {z | q s z = 0} := isClosed_eq (hq s) continuous_const
      obtain ⟨r, hr, hd⟩ := hcl.exists_infDist_eq_dist h θ
      refine ⟨r, fun z hz => ⟨hr, ?_⟩⟩
      have := Metric.infDist_le_dist_of_mem (x := θ) (show z ∈ {z | q s z = 0} from hz)
      rw [hd, Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm θ z] at this
      exact this
    · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ h⟩
  choose r hr using near
  have key : ∀ ε > 0, ∀ᶠ s in F, q s (r s) = 0 ∧ |r s - θ| < ε := by
    intro ε hε
    have hb : ∀ᶠ z in 𝓝 θ, |z - θ| < ε := by
      have := Metric.ball_mem_nhds θ hε
      filter_upwards [this] with z hz
      rwa [Metric.mem_ball, Real.dist_eq] at hz
    obtain ⟨a, a1, a2⟩ : ∃ a, |a - θ| < ε ∧ p a < 0 := by
      by_contra h
      push Not at h
      refine h2 (IsLocalMin.hasDerivAt_eq_zero (f := p) (a := θ) ?_ h1)
      filter_upwards [hb] with z hz
      rw [h0]; exact h z hz
    obtain ⟨b, b1, b2⟩ : ∃ b, |b - θ| < ε ∧ 0 < p b := by
      by_contra h
      push Not at h
      refine h2 (IsLocalMax.hasDerivAt_eq_zero (f := p) (a := θ) ?_ h1)
      filter_upwards [hb] with z hz
      rw [h0]; exact h z hz
    filter_upwards [(hc a).eventually (gt_mem_nhds a2), (hc b).eventually (lt_mem_nhds b2)] with s s1 s2
    obtain ⟨z, hz, hz'⟩ := intermediate_value_uIcc (hq s).continuousOn (show (0 : ℝ) ∈ Set.uIcc (q s a) (q s b) from Set.mem_uIcc.2 (Or.inl ⟨s1.le, s2.le⟩))
    have hzε : |z - θ| < ε := by
      rw [abs_lt] at a1 b1 ⊢
      rcases Set.mem_uIcc.1 hz with k | k <;> exact ⟨by linarith [k.1, k.2], by linarith [k.1, k.2]⟩
    exact ⟨(hr s z hz').1, (hr s z hz').2.trans_lt hzε⟩
  refine ⟨r, (key 1 one_pos).mono fun s h => h.1, Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun s h => ?_⟩
  rw [Real.dist_eq]; exact h.2

section

variable {L : Subfield ℝ} {U : Ultrafilter L}

/-- the element g of the ultrapower has the standard part z -/
def St (U : Ultrafilter L) (g : Germ (U : Filter L) L) (z : ℝ) : Prop :=
  ∃ f : L → L, g = (f : Germ (U : Filter L) L) ∧ Tendsto (fun s => (f s : ℝ)) U (𝓝 z)

theorem St.add {g g' : Germ (U : Filter L) L} {z z' : ℝ} (h : St U g z) (h' : St U g' z') : St U (g + g') (z + z') := by
  obtain ⟨f, rfl, h1⟩ := h; obtain ⟨f', rfl, h1'⟩ := h'
  exact ⟨f + f', rfl, by simpa using h1.add h1'⟩

theorem St.mul {g g' : Germ (U : Filter L) L} {z z' : ℝ} (h : St U g z) (h' : St U g' z') : St U (g * g') (z * z') := by
  obtain ⟨f, rfl, h1⟩ := h; obtain ⟨f', rfl, h1'⟩ := h'
  exact ⟨f * f', rfl, by simpa using h1.mul h1'⟩

theorem St.inv {g : Germ (U : Filter L) L} {z : ℝ} (h : St U g z) (hz : z ≠ 0) : St U g⁻¹ z⁻¹ := by
  obtain ⟨f, rfl, h1⟩ := h
  exact ⟨f⁻¹, rfl, by simpa using h1.inv₀ hz⟩

theorem St.const (c : L) : St U ((fun _ => c : L → L) : Germ (U : Filter L) L) c := ⟨_, rfl, tendsto_const_nhds⟩

/-- a homomorphism of F(a) that respects standard parts on F and at a respects them everywhere -/
theorem st_adjoin {F : Type} [Field F] [Algebra F ℝ] {a : ℝ} (σ : F⟮a⟯ →+* Germ (U : Filter L) L) (h1 : ∀ c : F, St U (σ (algebraMap F F⟮a⟯ c)) (algebraMap F ℝ c))
    (h2 : St U (σ (AdjoinSimple.gen F a)) a) (z : F⟮a⟯) : St U (σ z) z := by
  obtain ⟨z, hz⟩ := z
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => obtain rfl := Set.mem_singleton_iff.1 hx; exact h2
  | algebraMap c => exact h1 c
  | add x y hx hy ih ih' =>
    have := ih.add ih'
    rw [← map_add] at this; exact this
  | inv x hx ih =>
    by_cases h0 : x = 0
    · subst h0
      have e : (⟨0⁻¹, IntermediateField.inv_mem _ hx⟩ : F⟮a⟯) = ⟨0, hx⟩ := Subtype.ext inv_zero
      rw [e]; simpa using ih
    · have := ih.inv h0
      rw [← map_inv₀] at this; exact this
  | mul x y hx hy ih ih' =>
    have := ih.mul ih'
    rw [← map_mul] at this; exact this

end

/-- (1) to (3): one step -/
theorem alg_step (L : Subfield ℝ) (hL : ∀ z : ℝ, IsAlgebraic L z → z ∈ L) (t : ℝ) {N : Type} [Finite N] (x : N → ℝ) (hx : ∀ i, IsAlgebraic L⟮t⟯ (x i))
    (S : Finset (MvPolynomial N ℤ)) : ∃ y : N → ℝ, (∀ i, y i ∈ L) ∧ ∀ P ∈ S, (ev x P = 0 → ev y P = 0) ∧ (0 < ev x P → 0 < ev y P) := by
  classical
  by_cases htL : t ∈ L
  · refine ⟨x, fun i => hL _ ?_, fun P _ => ⟨id, id⟩⟩
    have hi : IsIntegral L t := (isAlgebraic_algebraMap (A := ℝ) (⟨t, htL⟩ : L)).isIntegral
    have : Algebra.IsAlgebraic L L⟮t⟯ := IntermediateField.isAlgebraic_adjoin_simple hi
    exact (hx i).restrictScalars L
  have htr : Transcendental L t := fun h => htL (hL t h)
  -- the ultrafilter
  have hne : (comap (fun s : L => (s : ℝ)) (𝓝 t)).NeBot := by
    rw [comap_neBot_iff]
    intro s hs
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open isOpen_interior ⟨t, mem_interior_iff_mem_nhds.2 hs⟩
    exact ⟨⟨(q : ℝ), SubfieldClass.ratCast_mem L q⟩, interior_subset hq⟩
  let U : Ultrafilter L := Ultrafilter.of (comap (fun s : L => (s : ℝ)) (𝓝 t))
  have hU : Tendsto (fun s : L => (s : ℝ)) U (𝓝 t) := tendsto_comap.mono_left (Ultrafilter.of_le _)
  let Ls := Germ (U : Filter L) L
  let co : (L → L) →+* Ls := Germ.coeRingHom (U : Filter L)
  letI : Algebra L Ls := (co.comp (Pi.constRingHom L L)).toAlgebra
  have co0 : ∀ f : L → L, co f = 0 ↔ ∀ᶠ s in (U : Filter L), f s = 0 := fun f => Germ.coe_eq
  let τ : Ls := co id
  have hτ : Transcendental L τ := by
    rintro ⟨p, hp, h0⟩
    have e : aeval τ p = co (fun s => p.eval s) := by
      rw [aeval_def, eval₂_eq_sum_range]
      have : (fun s : L => p.eval s) = ∑ i ∈ Finset.range (p.natDegree + 1), (fun _ => p.coeff i) * (id : L → L) ^ i := by
        funext s; rw [eval_eq_sum_range, Finset.sum_apply]; rfl
      rw [this, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow]; rfl
    rw [e, co0] at h0
    have hfin : (((fun s : L => (s : ℝ)) '' {s | p.IsRoot s})).Finite := (p.finite_setOfPred_isRoot hp).image _
    have ht' : t ∉ (fun s : L => (s : ℝ)) '' {s | p.IsRoot s} := by rintro ⟨s, -, hs⟩; exact htL (by rw [← hs]; exact s.2)
    have := hU.eventually (hfin.isClosed.isOpen_compl.mem_nhds ht')
    obtain ⟨s, s1, s2⟩ := (h0.and this).exists
    exact s2 ⟨s, s1, rfl⟩
  -- the homomorphism on L(t)
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : L⟮t⟯ →ₐ[L] Ls, σ₀ (AdjoinSimple.gen L t) = τ := by
    refine ⟨((L⟮τ⟯).val.comp (RatFunc.algEquivOfTranscendental τ hτ).toAlgHom).comp (RatFunc.algEquivOfTranscendental t htr).symm.toAlgHom, ?_⟩
    show ((RatFunc.algEquivOfTranscendental τ hτ ((RatFunc.algEquivOfTranscendental t htr).symm (AdjoinSimple.gen L t)) : L⟮τ⟯) : Ls) = τ
    rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]
  have st0 : ∀ z : L⟮t⟯, St U (σ₀ z) z := by
    refine st_adjoin σ₀.toRingHom (fun c => ?_) ?_
    · show St U (σ₀ (algebraMap L L⟮t⟯ c)) c
      rw [AlgHom.commutes]; exact St.const c
    · show St U (σ₀ (AdjoinSimple.gen L t)) t
      rw [hσ₀]; exact ⟨id, rfl, hU⟩
  -- the primitive element
  obtain ⟨θ, hθa, hθ⟩ : ∃ θ : ℝ, IsIntegral L⟮t⟯ θ ∧ ∀ i, x i ∈ (L⟮t⟯)⟮θ⟯ := by
    have hfin : FiniteDimensional L⟮t⟯ (IntermediateField.adjoin L⟮t⟯ (Set.range x)) :=
      IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (hx i).isIntegral)
    obtain ⟨θ, h⟩ := Field.exists_primitive_element L⟮t⟯ (IntermediateField.adjoin L⟮t⟯ (Set.range x))
    refine ⟨θ, (IsIntegral.of_finite L⟮t⟯ θ).map (IntermediateField.adjoin L⟮t⟯ (Set.range x)).val, fun i => ?_⟩
    have h1 : (⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin L⟮t⟯ (Set.range x)) ∈ (L⟮t⟯)⟮θ⟯ := by rw [h]; trivial
    have h2 := (IntermediateField.mem_map (f := (IntermediateField.adjoin L⟮t⟯ (Set.range x)).val) (L⟮t⟯)⟮θ⟯).2 ⟨_, h1, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    exact h2
  -- the zero of the moved polynomial
  letI : Algebra L⟮t⟯ Ls := σ₀.toRingHom.toAlgebra
  let m := minpoly L⟮t⟯ θ
  have hm : m.Monic := minpoly.monic hθa
  choose f hf hf' using fun i : ℕ => st0 (m.coeff i)
  have mval : ∀ {A : Type} [CommRing A] (φ : L⟮t⟯ →+* A) (a : A), eval₂ φ a m = a ^ m.natDegree + ∑ i ∈ Finset.range m.natDegree, φ (m.coeff i) * a ^ i := by
    intro A _ φ a
    conv_lhs => rw [hm.as_sum]
    show eval₂RingHom φ a _ = _
    simp only [map_add, map_sum, map_mul, map_pow]
    simp
  let Q : L → L[X] := fun s => X ^ m.natDegree + ∑ i ∈ Finset.range m.natDegree, C (f i s) * X ^ i
  have hQ : ∀ s, Q s ≠ 0 := by
    intro s
    refine (monic_X_pow_add ?_).ne_zero
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => (degree_C_mul_X_pow_le _ _).trans_lt ?_)
    exact_mod_cast Finset.mem_range.1 hi
  have Qv : ∀ s (a : ℝ), aeval a (Q s) = a ^ m.natDegree + ∑ i ∈ Finset.range m.natDegree, (f i s : ℝ) * a ^ i := by
    intro s a; simp only [Q, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]; rfl
  obtain ⟨r, r1, r2⟩ := root_near (F := (U : Filter L)) (p := fun a => aeval a m) (p' := aeval θ (derivative m)) (θ := θ) (minpoly.aeval _ _)
    (m.hasDerivAt_aeval θ)
    ((minpoly.irreducible hθa).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)) (fun s a => aeval a (Q s)) (fun s => by fun_prop) (fun a => by
      simp only [Qv]
      rw [aeval_def, mval]
      exact tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => (hf' i).mul_const _))
  let g : L → L := fun s => if h : r s ∈ L then ⟨r s, h⟩ else 0
  have hg : ∀ᶠ s in (U : Filter L), (g s : ℝ) = r s := by
    filter_upwards [r1] with s hs
    have : r s ∈ L := hL _ ⟨Q s, hQ s, hs⟩
    simp only [g]; rw [dif_pos this]
  have hroot : aeval (co g) m = 0 := by
    rw [aeval_def, mval]
    have e : ∀ i, (algebraMap L⟮t⟯ Ls) (m.coeff i) = co (f i) := fun i => hf i
    simp only [e]
    simp only [← map_pow, ← map_mul, ← map_sum, ← map_add]
    rw [co0]
    filter_upwards [r1, hg] with s s1 s2
    apply Subtype.ext
    rw [Qv, ← s2] at s1
    simpa using s1
  let σ : (L⟮t⟯)⟮θ⟯ →ₐ[L⟮t⟯] Ls := (algHomAdjoinIntegralEquiv L⟮t⟯ hθa).symm ⟨co g, (mem_aroots'.2 ⟨(hm.map (algebraMap L⟮t⟯ Ls)).ne_zero, hroot⟩)⟩
  have st1 : ∀ z : (L⟮t⟯)⟮θ⟯, St U (σ z) z := by
    refine st_adjoin σ.toRingHom (fun c => ?_) ?_
    · show St U (σ (algebraMap L⟮t⟯ (L⟮t⟯)⟮θ⟯ c)) c
      rw [AlgHom.commutes]; exact st0 c
    · show St U (σ (AdjoinSimple.gen L⟮t⟯ θ)) θ
      have : σ (AdjoinSimple.gen L⟮t⟯ θ) = co g := algHomAdjoinIntegralEquiv_symm_apply_gen _ _ _
      rw [this]
      exact ⟨g, rfl, r2.congr' (hg.mono fun s h => h.symm)⟩
  -- the point
  choose y hy hy' using fun i => st1 ⟨x i, hθ i⟩
  have sgn : ∀ P ∈ S, ∀ᶠ s in (U : Filter L), (ev x P = 0 → ev (fun i => (y i s : ℝ)) P = 0) ∧ (0 < ev x P → 0 < ev (fun i => (y i s : ℝ)) P) := by
    intro P _
    refine Filter.Eventually.and ?_ ?_
    · by_cases h0 : ev x P = 0
      · have h1 : ev (fun i => (⟨x i, hθ i⟩ : (L⟮t⟯)⟮θ⟯)) P = 0 := by
          apply Subtype.val_injective
          have := ev_hom ((L⟮t⟯)⟮θ⟯).val.toRingHom (fun i => (⟨x i, hθ i⟩ : (L⟮t⟯)⟮θ⟯)) P
          exact this.trans h0
        have h2 := ev_hom σ.toRingHom (fun i => (⟨x i, hθ i⟩ : (L⟮t⟯)⟮θ⟯)) P
        rw [h1, map_zero] at h2
        have h3 : ev (fun i => co (y i)) P = 0 := by
          rw [h2]; congr 1; funext i; exact (hy i).symm
        rw [← ev_hom, co0] at h3
        filter_upwards [h3] with s hs _
        have h4 := ev_hom (L.subtype.comp (Pi.evalRingHom (fun _ : L => L) s)) y P
        have h5 : (L.subtype.comp (Pi.evalRingHom (fun _ : L => L) s)) (ev y P) = 0 := by
          show ((ev y P s : L) : ℝ) = 0
          rw [hs]; rfl
        exact h4.symm.trans h5
      · exact Eventually.of_forall fun s h => absurd h h0
    · by_cases h0 : 0 < ev x P
      · have ht' : Tendsto (fun s i => (y i s : ℝ)) (U : Filter L) (𝓝 x) := tendsto_pi_nhds.2 fun i => hy' i
        have := ((ev_cont P).tendsto x).comp ht'
        exact (this.eventually (lt_mem_nhds h0)).mono fun s hs _ => hs
      · exact Eventually.of_forall fun s h => absurd h h0
  obtain ⟨s, hs⟩ := ((Finset.eventually_all S).2 sgn).exists
  exact ⟨fun i => y i s, fun i => (y i s).2, hs⟩

theorem alg_mono {A B : Subfield ℝ} (h : A ≤ B) {z : ℝ} (hz : IsAlgebraic A z) : IsAlgebraic B z := by
  obtain ⟨p, hp, h0⟩ := hz
  refine ⟨p.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hp, ?_⟩
  rw [aeval_def, eval₂_map]
  exact h0

/-- THE ALGEBRAIC POINT -/
theorem alg_point {N : Type} [Finite N] (x : N → ℝ) (S : Finset (MvPolynomial N ℤ)) :
    ∃ y : N → ℝ, (∀ i, IsAlgebraic ℚ (y i)) ∧ ∀ P ∈ S, (ev x P = 0 → ev y P = 0) ∧ (0 < ev x P → 0 < ev y P) := by
  classical
  have main : ∀ (T : Finset ℝ) (x : N → ℝ), (∀ i, IsAlgebraic (Subfield.closure (T : Set ℝ)) (x i)) →
      ∃ y : N → ℝ, (∀ i, IsAlgebraic ℚ (y i)) ∧ ∀ P ∈ S, (ev x P = 0 → ev y P = 0) ∧ (0 < ev x P → 0 < ev y P) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro x hx
      refine ⟨x, fun i => ?_, fun P _ => ⟨id, id⟩⟩
      have h1 : Subfield.closure ((∅ : Finset ℝ) : Set ℝ) ≤ (⊥ : IntermediateField ℚ ℝ).toSubfield := Subfield.closure_le.2 (by simp)
      have h2 : IsAlgebraic (⊥ : IntermediateField ℚ ℝ) (x i) := alg_mono h1 (hx i)
      exact h2.restrictScalars ℚ
    | insert t T _ ih =>
      intro x hx
      let K := Subfield.closure (T : Set ℝ)
      let L : Subfield ℝ := (algebraicClosure K ℝ).toSubfield
      have hL : ∀ z : ℝ, IsAlgebraic L z → z ∈ L := by
        intro z hz
        have hz' : IsAlgebraic (algebraicClosure K ℝ) z := hz
        exact mem_algebraicClosure_iff.2 (hz'.restrictScalars K)
      have hKL : K ≤ L := fun z hz => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (A := ℝ) (⟨z, hz⟩ : K))
      have hcl : Subfield.closure ((insert t T : Finset ℝ) : Set ℝ) ≤ (L⟮t⟯).toSubfield := by
        refine Subfield.closure_le.2 fun z hz => ?_
        rw [Finset.coe_insert] at hz
        rcases hz with rfl | hz
        · exact IntermediateField.mem_adjoin_simple_self L z
        · exact IntermediateField.algebraMap_mem L⟮t⟯ (⟨z, hKL (Subfield.subset_closure hz)⟩ : L)
      obtain ⟨y, y1, y2⟩ := alg_step L hL t x (fun i => alg_mono hcl (hx i)) S
      obtain ⟨w, w1, w2⟩ := ih y fun i => mem_algebraicClosure_iff.1 (y1 i)
      exact ⟨w, w1, fun P hP => ⟨fun h => (w2 P hP).1 ((y2 P hP).1 h), fun h => (w2 P hP).2 ((y2 P hP).2 h)⟩⟩
  have := Fintype.ofFinite N
  refine main (Finset.univ.image x) x fun i => ?_
  exact isAlgebraic_algebraMap (A := ℝ) (⟨x i, Subfield.subset_closure (by simp)⟩ : Subfield.closure ((Finset.univ.image x : Finset ℝ) : Set ℝ))

end PT4.Face
