/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.LeastField
public import Library.ComplexSolutions.NearPoint

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The degree of the least field of realization

PRINTED TEXT. Proposition. Let `P` be a projectively unique `d`-polytope with `N` vertices. Then the degree over `ℚ` of the least field of realization of `P` is at most `(2d+3)^(d(N-d-1))`. For `d = 4` this is `11^(4(N-5))`. So a projectively
unique 4-polytope with the least field `K` has at least `5 + log [K:ℚ] / (4 log 11)` vertices.

STATEMENTS. `isolated_degree` (known; the degree of an isolated real zero), `small_field` (a realization over a field of small degree), `least_field_degree` (the base `2d+2`), `least_field_degree_printed` (the proposition), `vertices_ge` (dimension 4).
The definitions are those of `UniquePolytopes.Challenge`. No hypothesis beyond the statements; every dimension. The hand proof and the fidelity statement are at each theorem.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MvPolynomial Filter Topology

namespace UniquePolytopes.Degree

section lemmaA
variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- the partial derivative along a coordinate line -/
theorem deriv_line (p : MvPolynomial σ ℝ) (x : σ → ℝ) (i : σ) : HasDerivAt (fun t : ℝ => eval (Function.update x i t) p) (eval x (pderiv i p)) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (x i) a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun t : ℝ => Function.update x i t j) (if j = i then 1 else 0) (x i) := by
      by_cases q : j = i
      · subst q; simp only [Function.update_self, ite_true]; exact hasDerivAt_id' (x j)
      · simpa [q] using hasDerivAt_const (x i) (x j)
    have := hp.mul hj
    simp only [map_mul, eval_X, Derivation.leibniz, smul_eq_mul, map_add, pderiv_X]
    refine this.congr_deriv ?_
    rw [Function.update_eq_self]
    by_cases q : j = i
    · subst q; simp; ring
    · simp [q]; ring

theorem deg_pderiv {p : MvPolynomial σ ℚ} {e : ℕ} (he : 1 ≤ e) (hp : p.totalDegree ≤ e) (i : σ) : (pderiv i p).totalDegree < e := by
  rw [p.as_sum, map_sum]
  refine lt_of_le_of_lt (totalDegree_finsetSum_le (d := e - 1) fun s hs => ?_) (by omega)
  rw [pderiv_monomial]
  by_cases h : s i = 0
  · simp [h]
  refine (totalDegree_monomial_le _ _).trans ?_
  have d := le_totalDegree hs
  have deg : ∀ s : σ →₀ ℕ, (s.sum fun _ k => k) = ∑ i, s i := fun s => Finsupp.sum_fintype _ _ fun _ => rfl
  have e1 : ((s - Finsupp.single i 1 : σ →₀ ℕ).sum fun _ => id) = ∑ j, (s - Finsupp.single i 1 : σ →₀ ℕ) j := deg _
  rw [e1]; rw [deg] at d
  have : ∑ j, (s - Finsupp.single i 1 : σ →₀ ℕ) j < ∑ j, s j := Finset.sum_lt_sum (fun j _ => by simp only [Finsupp.tsub_apply]; omega) ⟨i, Finset.mem_univ _, by simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega⟩
  omega

/-- near an isolated zero `p` of `g ≥ 0` there is, for each small `t > 0`, a critical point of `g + t ∑ x_i^(e+1)` -/
theorem crit {e : ℕ} (g : MvPolynomial σ ℝ) (pos : ∀ x, 0 ≤ eval x g) {p : σ → ℝ} (h0 : eval p g = 0) (hi : ∀ᶠ x in 𝓝 p, eval x g = 0 → x = p) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ x ∈ Metric.ball p ρ, ∀ i, t * (e + 1) * x i ^ e + eval x (pderiv i g) = 0 := by
  classical
  let ph : MvPolynomial σ ℝ := ∑ i, X i ^ (e + 1)
  obtain ⟨r1', hr1', h1'⟩ := Metric.eventually_nhds_iff_ball.1 hi
  let r := min (r1' / 2) (ρ / 2)
  have r0 : 0 < r := by positivity
  have rr : r < r1' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have rρ : r < ρ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have r1 : ∀ x ∈ Metric.closedBall p r, eval x g = 0 → x = p := fun x hx => h1' x (Metric.closedBall_subset_ball rr hx)
  have cb : IsCompact (Metric.closedBall p r) := isCompact_closedBall p r
  have cg : ∀ q : MvPolynomial σ ℝ, Continuous fun x : σ → ℝ => eval x q := fun q => MvPolynomial.continuous_eval q
  have sp : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.sphere p r, δ ≤ eval x g := by
    rcases (Metric.sphere p r).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by rw [h]; simp⟩
    · obtain ⟨x, hx, m⟩ := (isCompact_sphere p r).exists_isMinOn h (cg g).continuousOn
      refine ⟨eval x g, lt_of_le_of_ne (pos x) fun q => ?_, fun y hy => m hy⟩
      have := r1 x (Metric.sphere_subset_closedBall hx) q.symm
      rw [this, Metric.mem_sphere, dist_self] at hx
      linarith
  obtain ⟨δ, δ0, hδ⟩ := sp
  obtain ⟨M, hM⟩ := cb.exists_bound_of_continuousOn (cg ph).continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM p (Metric.mem_closedBall_self r0.le))
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ / (2 * M + 1) by positivity)] with t ht
  have t0 : 0 < t := ht.1
  have t1 : t * (2 * M + 1) < δ := (lt_div_iff₀ (by positivity)).1 ht.2
  let G : MvPolynomial σ ℝ := g + C t * ph
  have eG : ∀ x, eval x G = eval x g + t * eval x ph := fun x => by simp [G]
  obtain ⟨x, hx, m⟩ := cb.exists_isMinOn ⟨p, Metric.mem_closedBall_self r0.le⟩ (cg G).continuousOn
  have hb : x ∈ Metric.ball p r := by
    rcases lt_or_eq_of_le (Metric.mem_closedBall.1 hx) with q | q
    · exact q
    · exfalso
      have a1 := hδ x q
      have a2 : eval x G ≤ eval p G := m (Metric.mem_closedBall_self r0.le)
      rw [eG, eG, h0] at a2
      have a3 := abs_le.1 (hM x hx)
      have a4 := abs_le.1 (hM p (Metric.mem_closedBall_self r0.le))
      nlinarith [mul_le_mul_of_nonneg_left a3.1 t0.le, mul_le_mul_of_nonneg_left a4.2 t0.le]
  refine ⟨x, Metric.ball_subset_ball rρ.le hb, fun i => ?_⟩
  have lm : IsLocalMin (fun s : ℝ => eval (Function.update x i s) G) (x i) := by
    have c : ContinuousAt (fun s : ℝ => Function.update x i s) (x i) := (continuous_const.update i continuous_id).continuousAt
    have nb : Metric.closedBall p r ∈ 𝓝 (Function.update x i (x i)) := by
      rw [Function.update_eq_self]; exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hb) Metric.ball_subset_closedBall
    filter_upwards [c nb] with s hs
    rw [Function.update_eq_self]; exact m hs
  have z := lm.hasDerivAt_eq_zero (deriv_line G x i)
  have pp : pderiv i ph = C ((e : ℝ) + 1) * X i ^ e := by
    simp only [ph, map_sum]
    rw [Finset.sum_eq_single i]
    · rw [pderiv_pow, pderiv_X_self]; simp
    · intro j _ hj
      rw [pderiv_pow, pderiv_X_of_ne hj]; simp
    · simp
  simp only [G, map_add, pderiv_C_mul, pp] at z
  have cc : eval x (C (e : ℝ) + C 1 : MvPolynomial σ ℝ) = e + 1 := by rw [map_add, eval_C, eval_C]
  rw [map_mul, map_mul, eval_C, cc, map_pow, eval_X] at z
  linarith

/-! ### Reduction to the monomials with all exponents below `e` -/

/-- the equations `x_i^e + u q_i(x) = 0` -/
def Eqs (e : ℕ) (q : σ → MvPolynomial σ ℚ) (u : ℝ) (x : σ → ℝ) : Prop := ∀ i, x i ^ e + u * aeval x (q i) = 0

/-- on the solutions of the equations, `f` is a combination of the small monomials with coefficients that are polynomials in `u` over `ℚ` -/
def Rep (e : ℕ) (q : σ → MvPolynomial σ ℚ) (f : ℝ → (σ → ℝ) → ℝ) : Prop :=
  ∃ c : (σ → Fin e) → Polynomial ℚ, ∀ u x, Eqs e q u x → f u x = ∑ b, Polynomial.aeval u (c b) * ∏ i, x i ^ (b i : ℕ)

variable {e : ℕ} {q : σ → MvPolynomial σ ℚ}

theorem Rep.congr {f f' : ℝ → (σ → ℝ) → ℝ} (h : Rep e q f) (hf : ∀ u x, Eqs e q u x → f' u x = f u x) : Rep e q f' := by
  obtain ⟨c, hc⟩ := h; exact ⟨c, fun u x hx => (hf u x hx).trans (hc u x hx)⟩

theorem Rep.zero : Rep e q fun _ _ => 0 := ⟨0, fun u x _ => by simp⟩

theorem Rep.add {f f' : ℝ → (σ → ℝ) → ℝ} (h : Rep e q f) (h' : Rep e q f') : Rep e q fun u x => f u x + f' u x := by
  obtain ⟨c, hc⟩ := h; obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', fun u x hx => by simp only [hc u x hx, hc' u x hx, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩

theorem Rep.pmul {f : ℝ → (σ → ℝ) → ℝ} (h : Rep e q f) (r : Polynomial ℚ) : Rep e q fun u x => Polynomial.aeval u r * f u x := by
  obtain ⟨c, hc⟩ := h
  exact ⟨fun b => r * c b, fun u x hx => by simp only [hc u x hx, map_mul, Finset.mul_sum, mul_assoc]⟩

theorem Rep.sum {κ : Type*} (S : Finset κ) {f : κ → ℝ → (σ → ℝ) → ℝ} (h : ∀ k ∈ S, Rep e q (f k)) : Rep e q fun u x => ∑ k ∈ S, f k u x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Rep.zero
  | insert a S ha ih =>
    refine ((h a (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))).congr fun u x _ => ?_
    rw [Finset.sum_insert ha]

theorem rep_mono (hq : ∀ i, (q i).totalDegree < e) : ∀ N : ℕ, ∀ s : σ →₀ ℕ, ∑ i, s i ≤ N → Rep e q fun _ x => ∏ i, x i ^ s i := by
  have deg : ∀ s : σ →₀ ℕ, (s.sum fun _ k => k) = ∑ i, s i := fun s => Finsupp.sum_fintype _ _ fun _ => rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s hs
    by_cases H : ∀ i, s i < e
    · refine ⟨fun b => if b = fun i => ⟨s i, H i⟩ then 1 else 0, fun u x _ => ?_⟩
      rw [Finset.sum_eq_single (fun i => ⟨s i, H i⟩) (fun b _ hb => by simp [hb]) (by simp)]
      simp
    · push Not at H
      obtain ⟨i, hi⟩ := H
      have h1 : Rep e q fun u x => Polynomial.aeval u (-Polynomial.X : Polynomial ℚ) *
          ∑ m ∈ (q i).support, Polynomial.aeval u (Polynomial.C ((q i).coeff m)) * ∏ j, x j ^ (m + (s - Finsupp.single i e)) j := by
        refine Rep.pmul (Rep.sum _ fun m hm => Rep.pmul (ih _ ?_ (m + (s - Finsupp.single i e)) le_rfl) _) _
        have d1 := le_totalDegree hm
        rw [deg] at d1
        have d2 := hq i
        have d3 : ∑ j, (s - Finsupp.single i e) j + e = ∑ j, s j := by
          have : ∑ j, Finsupp.single i e j = e := by rw [Finset.sum_eq_single i (fun j _ hj => Finsupp.single_eq_of_ne hj) (by simp), Finsupp.single_eq_same]
          conv_lhs => rw [← this]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = i
          · subst hj; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj]; omega
        have d4 : ∑ j, (m + (s - Finsupp.single i e)) j = ∑ j, m j + ∑ j, (s - Finsupp.single i e) j := by simp only [Finsupp.add_apply, Finset.sum_add_distrib]
        omega
      refine h1.congr fun u x hx => ?_
      have hx := hx i
      rw [aeval_def, eval₂_eq'] at hx
      have r0 : ∀ m : σ →₀ ℕ, ∏ j, x j ^ (m + (s - Finsupp.single i e)) j = (∏ j, x j ^ m j) * ∏ j, x j ^ (s - Finsupp.single i e) j := fun m => by
        simp only [← Finset.prod_mul_distrib, ← pow_add]; rfl
      have r1 : ∏ j, x j ^ s j = x i ^ e * ∏ j, x j ^ (s - Finsupp.single i e) j := by
        have : x i ^ e = ∏ j, x j ^ (Finsupp.single i e j) := by
          rw [Finset.prod_eq_single i (fun j _ hj => by rw [Finsupp.single_eq_of_ne hj, pow_zero]) (by simp), Finsupp.single_eq_same]
        rw [this, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← pow_add]; congr 1
        by_cases hj : j = i
        · subst hj; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj]; omega
      simp only [r0, r1, map_neg, Polynomial.aeval_X, Polynomial.aeval_C, ← mul_assoc]
      rw [← Finset.sum_mul]
      linear_combination (∏ j, x j ^ (s - Finsupp.single i e) j) * hx

theorem rep_poly (hq : ∀ i, (q i).totalDegree < e) (p : MvPolynomial σ ℚ) : Rep e q fun _ x => aeval x p := by
  refine (Rep.sum p.support (f := fun m u x => Polynomial.aeval u (Polynomial.C (p.coeff m)) * ∏ j, x j ^ m j) fun m _ => (rep_mono hq _ m le_rfl).pmul _).congr fun u x _ => ?_
  rw [aeval_def, eval₂_eq']
  simp only [Polynomial.aeval_C]

/-- the value of a polynomial at a solution is a root of a monic polynomial of degree `e^s` whose coefficients are polynomials in `u` over `ℚ` -/
theorem char_root (he : 1 ≤ e) (hq : ∀ i, (q i).totalDegree < e) (l : MvPolynomial σ ℚ) :
    ∃ P : Polynomial (Polynomial ℚ), P.Monic ∧ P.natDegree = e ^ Fintype.card σ ∧
      ∀ u x, Eqs e q u x → (P.map (Polynomial.aeval u : Polynomial ℚ →ₐ[ℚ] ℝ).toRingHom).eval (aeval x l) = 0 := by
  classical
  have h : ∀ b : σ → Fin e, Rep e q fun _ x => aeval x l * ∏ i, x i ^ (b i : ℕ) := fun b =>
    (rep_poly hq (l * ∏ i, X i ^ (b i : ℕ))).congr fun u x _ => by simp
  choose M hM using h
  refine ⟨(Matrix.of M).charpoly, Matrix.charpoly_monic _, by rw [Matrix.charpoly_natDegree_eq_dim]; simp, fun u x hx => ?_⟩
  rw [← Matrix.charpoly_map, Matrix.eval_charpoly]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun b => ∏ i, x i ^ (b i : ℕ), fun h0 => ?_, ?_⟩
  · have := congrFun h0 fun _ => ⟨0, he⟩
    simp at this
  · funext b
    rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    have := hM b u x hx
    simp only [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    exact this

/-- the limit `u → ∞` -/
theorem limit_root {P : Polynomial (Polynomial ℚ)} (hP : P.Monic) {y0 : ℝ}
    (h : ∀ r > 0, ∃ t : ℝ, 0 < t ∧ t < r ∧ ∃ y, |y - y0| < r ∧ (P.map (Polynomial.aeval t⁻¹ : Polynomial ℚ →ₐ[ℚ] ℝ).toRingHom).eval y = 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ P.natDegree ∧ Polynomial.aeval y0 Q = 0 := by
  let m := P.natDegree
  let D := (Finset.range (m + 1)).sup fun j => (P.coeff j).natDegree
  have hD : ∀ j ∈ Finset.range (m + 1), (P.coeff j).natDegree ≤ D := fun j hj => Finset.le_sup (f := fun j => (P.coeff j).natDegree) hj
  let Q : Polynomial ℚ := ∑ j ∈ Finset.range (m + 1), Polynomial.C ((P.coeff j).coeff D) * Polynomial.X ^ j
  have cQ : ∀ j ∈ Finset.range (m + 1), Q.coeff j = (P.coeff j).coeff D := fun j hj => by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left hj]
  let Φ : ℝ × ℝ → ℝ := fun z => ∑ j ∈ Finset.range (m + 1), Polynomial.aeval z.1 (Polynomial.reflect D (P.coeff j)) * z.2 ^ j
  have cΦ : Continuous Φ := by
    refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ (continuous_snd.pow j)
    exact (Polynomial.continuous_aeval _).comp continuous_fst
  have Φ0 : Φ (0, y0) = Polynomial.aeval y0 Q := by
    simp only [Φ, Q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← Polynomial.coeff_zero_eq_aeval_zero', Polynomial.coeff_reflect]
    simp [Polynomial.revAt_le (Nat.zero_le D)]
  refine ⟨Q, fun h0 => ?_, ?_, ?_⟩
  · by_cases hD0 : D = 0
    · have h1 := cQ m (Finset.mem_range.2 (by omega))
      rw [h0, show P.coeff m = 1 from hP, hD0] at h1
      simp at h1
    · obtain ⟨j, hj, h1⟩ := Finset.exists_mem_eq_sup (Finset.range (m + 1)) ⟨0, Finset.mem_range.2 (by omega)⟩ fun j => (P.coeff j).natDegree
      have h2 := cQ j hj
      have h1 : D = (P.coeff j).natDegree := h1
      rw [h0, Polynomial.coeff_zero, h1] at h2
      have h3 := Polynomial.leadingCoeff_eq_zero.1 h2.symm
      rw [h3, Polynomial.natDegree_zero] at h1
      exact hD0 h1
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.1 hj; omega
  · rw [← Φ0]
    by_contra hne
    have ho := (isOpen_ne.preimage cΦ).mem_nhds (show (0, y0) ∈ Φ ⁻¹' {z | z ≠ 0} from hne)
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 ho
    obtain ⟨t, t0, tr, y, hy, hz⟩ := h r hr
    refine hb (show (t, y) ∈ Metric.ball (0, y0) r from ?_) ?_
    · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨by simpa [abs_of_pos t0] using tr, hy⟩
    · change ∑ j ∈ Finset.range (m + 1), Polynomial.aeval t (Polynomial.reflect D (P.coeff j)) * y ^ j = 0
      have ti : (t⁻¹) ^ D ≠ 0 := pow_ne_zero _ (inv_ne_zero t0.ne')
      refine (mul_eq_zero.1 ?_).resolve_right ti
      rw [Finset.sum_mul]
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range] at hz
      rw [← hz]
      refine Finset.sum_congr rfl fun j hj => ?_
      let _ : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero t0.ne')
      have h5 := Polynomial.eval₂_reflect_mul_pow (algebraMap ℚ ℝ) t⁻¹ D (P.coeff j) (hD j hj)
      rw [invOf_eq_inv, inv_inv] at h5
      change Polynomial.eval₂ (algebraMap ℚ ℝ) t (Polynomial.reflect D (P.coeff j)) * y ^ j * t⁻¹ ^ D = Polynomial.eval₂ (algebraMap ℚ ℝ) t⁻¹ (P.coeff j) * y ^ j
      rw [← h5]; ring

/-- each polynomial value at an isolated zero is a root of a nonzero rational polynomial of degree at most `e^s` -/
theorem value_root (he : 1 ≤ e) (g : MvPolynomial σ ℚ) (hg : g.totalDegree ≤ e) (pos : ∀ x : σ → ℝ, 0 ≤ aeval x g) {a : σ → ℝ} (h0 : aeval a g = 0)
    (hi : ∀ᶠ x : σ → ℝ in 𝓝 a, aeval x g = 0 → x = a) (l : MvPolynomial σ ℚ) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ^ Fintype.card σ ∧ Polynomial.aeval (aeval a l) Q = 0 := by
  let G : MvPolynomial σ ℝ := map (algebraMap ℚ ℝ) g
  have hG : ∀ (x : σ → ℝ) (p : MvPolynomial σ ℚ), eval x (map (algebraMap ℚ ℝ) p) = aeval x p := fun x p => by rw [eval_map, aeval_def]
  let q : σ → MvPolynomial σ ℚ := fun i => C (1 / ((e : ℚ) + 1)) * pderiv i g
  have hq : ∀ i, (q i).totalDegree < e := fun i => by
    refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]; exact deg_pderiv he hg i
  obtain ⟨P, P1, P2, P3⟩ := char_root he hq l
  rw [← P2]
  refine limit_root P1 fun r hr => ?_
  have cl : Continuous fun x : σ → ℝ => aeval x l := by simp only [← hG]; exact MvPolynomial.continuous_eval _
  obtain ⟨ρ, hρ, h1⟩ := Metric.continuousAt_iff.1 (cl.continuousAt (x := a)) r hr
  have h2 := crit (e := e) G (fun x => by rw [hG]; exact pos x) (p := a) (by rw [hG]; exact h0) (by simpa only [hG, G] using hi) hρ
  obtain ⟨t, ⟨x, hx, h3⟩, ht⟩ := (h2.and (Ioo_mem_nhdsGT hr)).exists
  refine ⟨t, ht.1, ht.2, aeval x l, h1 hx, P3 _ _ fun i => ?_⟩
  have h4 := h3 i
  rw [pderiv_map, hG] at h4
  have e0 : (e : ℝ) + 1 ≠ 0 := by positivity
  have t0 := ht.1.ne'
  simp only [q, map_mul, aeval_C]
  have : (algebraMap ℚ ℝ) (1 / ((e : ℚ) + 1)) = 1 / ((e : ℝ) + 1) := by simp
  rw [this]
  field_simp
  linear_combination h4

/-- **The degree of an isolated real zero.** Let `g` be a polynomial in `s` variables with rational coefficients, of degree at most `e` with `e ≥ 1`, and `g ≥ 0` on `ℝ^s`. Let `a` be an isolated point of the set of the real zeros of `g`. Then the field
`ℚ(a)` that the coordinates of `a` generate has degree at most `e^s` over `ℚ`.

SOURCE. Known: K. A. Hansen, M. Koucky, N. Lauritzen, P. B. Miltersen, E. P. Tsigaridas, Exact algorithms for solving stochastic games, arXiv:1202.3898, Theorem 23, for isolated real solutions of a system of integer polynomials of degree at
most `D`, with the bound `(2D+1)^s` for each coordinate. The proof here uses the same deformation. The theorem is proved here and not assumed.
HAND PROOF. For small `t > 0` a minimum of `g + t ∑ x_i^(e+1)` on a small closed ball about `a` lies inside the ball (`crit`): on the sphere `g` is at least a positive number, and at `a` it is `0`. At this point `x_t` we have
`x_i^e = -(∂g/∂x_i)/((e+1)t)`, and the right side has degree below `e`. So each monomial is, at `x_t`, a combination of the `e^s` monomials with all exponents below `e`, with coefficients in `ℚ[1/t]` (`rep_mono`). For a rational polynomial `l`
the multiplication by `l` is a matrix over `ℚ[1/t]` of size `e^s`, and the vector of the monomials at `x_t` is an eigenvector with the eigenvalue `l(x_t)`; it is not `0`, because one entry is `1`. So `l(x_t)` is a root of the characteristic
polynomial (`char_root`), which is monic of degree `e^s`. Multiply by the power `t^D`, where `D` is the largest degree in `1/t` of a coefficient, and let `t` tend to `0`: `l(a)` is a root of a nonzero rational polynomial of degree at most
`e^s` (`limit_root`, `value_root`). With `l = x_i` the coordinates are algebraic. A primitive element of `ℚ(a)` is `l(a)` for some `l`.
FIDELITY. No difference from the words above. -/
theorem isolated_degree (he : 1 ≤ e) (g : MvPolynomial σ ℚ) (hg : g.totalDegree ≤ e) (pos : ∀ x : σ → ℝ, 0 ≤ aeval x g) {a : σ → ℝ} (h0 : aeval a g = 0)
    (hi : ∀ᶠ x : σ → ℝ in 𝓝 a, aeval x g = 0 → x = a) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range a)) ∧ Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range a)) ≤ e ^ Fintype.card σ := by
  have H := value_root he g hg pos h0 hi
  have int : ∀ i, IsIntegral ℚ (a i) := fun i => by
    obtain ⟨Q, Q0, -, Q2⟩ := H (X i)
    rw [aeval_X] at Q2
    exact (isAlgebraic_iff_isIntegral).1 ⟨Q, Q0, Q2⟩
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range a)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact int i)
  refine ⟨fd, ?_⟩
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ (Set.range a))
  have alg : (IntermediateField.adjoin ℚ (Set.range a)).toSubalgebra = Algebra.adjoin ℚ (Set.range a) :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun x hx => by obtain ⟨i, rfl⟩ := hx; exact (int i).isAlgebraic)
  have mem : (θ : ℝ) ∈ Algebra.adjoin ℚ (Set.range a) := by rw [← alg]; exact θ.2
  rw [Algebra.adjoin_range_eq_range_aeval] at mem
  obtain ⟨l, hl⟩ := mem
  obtain ⟨Q, Q0, Q1, Q2⟩ := H l
  have hl : aeval a l = (θ : ℝ) := hl
  rw [hl] at Q2
  have Q3 : Polynomial.aeval θ Q = 0 := Subtype.ext (by simpa using Q2)
  rw [Field.primitive_element_iff_minpoly_natDegree_eq] at hθ
  rw [← hθ]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ θ Q3) Q0).trans Q1

end lemmaA

section partB
open Module PL.F2 UniquePolytopes.Challenge
open PT4Fin (Eh Fct face_iff finrank_Eh form_unique hom span_of_affine zero_on_span)

/-- independent linear forms take given values at one vector -/
theorem solve {V κ : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {ψ : κ → Dual ℝ V} (h : LinearIndependent ℝ ψ) (b : κ → ℝ) : ∃ x : V, ∀ k, ψ k x = b k := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Finsupp.linearCombination ℝ ψ) (LinearMap.ker_eq_bot.2 h)
  let F : Dual ℝ (Dual ℝ V) := (Finsupp.linearCombination ℝ b).comp g
  refine ⟨(Module.evalEquiv ℝ V).symm F, fun k => ?_⟩
  rw [Module.apply_evalEquiv_symm_apply]
  have h1 := LinearMap.congr_fun hg (Finsupp.single k 1)
  rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul] at h1
  change Finsupp.linearCombination ℝ b (g (ψ k)) = b k
  rw [h1]; simp

/-- **the normal form.** Among the entries `E` of a matrix that are not `0` there is a set `T` that meets each column that `E` meets, such that positive factors of the rows and the columns make all entries of `T` equal to
`1` or `-1`, and positive factors that change no entry of `T` change no entry of `E`. -/
theorem scaling {J I : Type} [Finite J] [Finite I] [DecidableEq J] [DecidableEq I] (E : Set (J × I)) (c : J → I → ℝ) (hc : ∀ p ∈ E, c p.1 p.2 ≠ 0) :
    ∃ T ⊆ E, (∀ i, (∃ j, (j, i) ∈ E) → ∃ j, (j, i) ∈ T) ∧
      (∃ (r : J → ℝ) (s : I → ℝ), (∀ j, 0 < r j) ∧ (∀ i, 0 < s i) ∧ ∀ p ∈ T, |r p.1 * c p.1 p.2 * s p.2| = 1) ∧
      ∀ (r : J → ℝ) (s : I → ℝ), (∀ j, 0 < r j) → (∀ i, 0 < s i) → (∀ p ∈ T, r p.1 * s p.2 = 1) → ∀ p ∈ E, r p.1 * s p.2 = 1 := by
  have := Fintype.ofFinite J
  have := Fintype.ofFinite I
  let φ : E → Dual ℝ ((J → ℝ) × (I → ℝ)) := fun p => (LinearMap.proj p.1.1 : (J → ℝ) →ₗ[ℝ] ℝ).comp (LinearMap.fst ℝ (J → ℝ) (I → ℝ)) + (LinearMap.proj p.1.2 : (I → ℝ) →ₗ[ℝ] ℝ).comp (LinearMap.snd ℝ (J → ℝ) (I → ℝ))
  have hφ : ∀ p x, φ p x = x.1 p.1.1 + x.2 p.1.2 := fun p x => rfl
  obtain ⟨κ, a, -, hs, hli⟩ := exists_linearIndependent' ℝ φ
  have hker : ∀ x, (∀ k, φ (a k) x = 0) → ∀ p, φ p x = 0 := fun x hx p => by
    have h1 : φ p ∈ Submodule.span ℝ (Set.range (φ ∘ a)) := by rw [hs]; exact Submodule.subset_span ⟨p, rfl⟩
    have h2 : Submodule.span ℝ (Set.range (φ ∘ a)) ≤ LinearMap.ker (Dual.eval ℝ _ x) := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hx k
    exact h2 h1
  refine ⟨Set.range fun k => (a k).1, by rintro _ ⟨k, rfl⟩; exact (a k).2, ?_, ?_, ?_⟩
  · rintro i ⟨j, hj⟩
    by_contra hn
    have h1 := hker (0, Pi.single i 1) (fun k => ?_) ⟨(j, i), hj⟩
    · rw [hφ] at h1; simp at h1
    · rw [hφ]
      have : (a k).1.2 ≠ i := fun h => hn ⟨(a k).1.1, k, by rw [← h]⟩
      simp [this]
  · obtain ⟨x, hx⟩ := solve hli fun k => -Real.log |c (a k).1.1 (a k).1.2|
    refine ⟨fun j => Real.exp (x.1 j), fun i => Real.exp (x.2 i), fun _ => Real.exp_pos _, fun _ => Real.exp_pos _, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h1 : x.1 (a k).1.1 + x.2 (a k).1.2 = -Real.log |c (a k).1.1 (a k).1.2| := hx k
    have h2 := abs_pos.2 (hc _ (a k).2)
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), mul_right_comm, ← Real.exp_add, h1, Real.exp_neg, Real.exp_log h2, inv_mul_cancel₀ h2.ne']
  · intro r s hr hsp hT p hp
    have h1 := hker (fun j => Real.log (r j), fun i => Real.log (s i)) (fun k => ?_) ⟨p, hp⟩
    · have h1 : Real.log (r p.1) + Real.log (s p.2) = 0 := h1
      rw [← Real.log_mul (hr _).ne' (hsp _).ne'] at h1
      exact Real.eq_one_of_pos_of_log_eq_zero (mul_pos (hr _) (hsp _)) h1
    · change Real.log (r (a k).1.1) + Real.log (s (a k).1.2) = 0
      rw [← Real.log_mul (hr _).ne' (hsp _).ne', hT _ ⟨k, rfl⟩, Real.log_one]

/-- a realization over `L` from homogeneous coordinates over `L` -/
theorem realize {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ} (hv : IsPolytope v) (L : Subfield ℝ) (Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ))
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) {y : ι → Fin (d + 1) → ℝ} (hy : ∀ i, y i = s i • Θ (1, v i)) (yL : ∀ i j, y i j ∈ L) : HasRealizationOver v L := by
  classical
  have : Nonempty ι := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h1 := hv.1
    rw [Set.range_eq_empty, AffineSubspace.span_empty] at h1
    exact AffineSubspace.bot_ne_top ℝ _ _ h1
  let Λ : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (Fin d → ℝ) ∘ₗ Θ.symm.toLinearMap
  have hΛ : ∀ i, 0 < Λ (y i) := fun i => by
    show 0 < (Θ.symm (y i)).1
    rw [hy, map_smul, LinearEquiv.symm_apply_apply]
    show 0 < s i * 1
    rw [mul_one]; exact hs i
  obtain ⟨q, hq⟩ := Strength.exists_rat y (fun j => Λ (Pi.single j 1)) fun i => by
    have : Λ (y i) = ∑ j, Λ (Pi.single j 1) * y i j := by
      conv_lhs => rw [pi_eq_sum_univ' (y i)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    rw [← this]; exact hΛ i
  obtain ⟨j0, hj0⟩ : ∃ j, q j ≠ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := hq i
    simp [hn] at this
  let ψ : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ × (Fin d → ℝ) := LinearMap.prod (∑ j, (q j : ℝ) • LinearMap.proj j) (LinearMap.pi fun k => LinearMap.proj (j0.succAbove k))
  have hψ : ∀ z, ψ z = (∑ j, (q j : ℝ) * z j, fun k => z (j0.succAbove k)) := fun z => by
    refine Prod.ext ?_ rfl
    simp [ψ]
  have inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    rw [hψ] at hz
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    have h3 : ∀ j, j ≠ j0 → z j = 0 := fun j hj => by
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      exact congrFun h2 k
    simp only [Prod.fst_zero] at h1
    rw [Finset.sum_eq_single j0 (fun j _ hj => by rw [h3 j hj, mul_zero]) (fun hn => absurd (Finset.mem_univ _) hn)] at h1
    funext j
    by_cases hj : j = j0
    · rw [hj]; exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hj0)
    · exact h3 j hj
  let Ψ := LinearEquiv.ofInjectiveOfFinrankEq ψ inj (by simp [add_comm])
  have hΨ : ∀ z, Ψ z = ψ z := fun z => rfl
  let H : ι → ℝ := fun i => ∑ j, (q j : ℝ) * y i j
  let w : ι → Fin d → ℝ := fun i k => y i (j0.succAbove k) / H i
  have pr : IsProjIso v w (Equiv.refl ι) := by
    refine ⟨Θ.trans Ψ, fun i => (s i)⁻¹ * H i, fun i => ⟨mul_pos (inv_pos.2 (hs i)) (hq i), ?_⟩⟩
    have e1 : Θ (1, v i) = (s i)⁻¹ • y i := by rw [hy, smul_smul, inv_mul_cancel₀ (hs i).ne', one_smul]
    show Ψ (Θ (1, v i)) = _
    rw [e1, map_smul, hΨ, hψ, mul_smul]
    congr 1
    have p' : H i ≠ 0 := (hq i).ne'
    refine Prod.ext ?_ (funext fun k => ?_)
    · show _ = H i * 1; rw [mul_one]
    · show y i (j0.succAbove k) = H i * (y i (j0.succAbove k) / H i)
      rw [mul_div_cancel₀ _ p']
  have HK : ∀ i, H i ∈ L := fun i => L.sum_mem fun j _ => L.mul_mem (SubfieldClass.ratCast_mem L _) (yL i j)
  exact ⟨ι, inferInstance, w, PT4.Face.proj_polytope hv pr, ⟨_, PT4.PapLay.proj_comb pr⟩, fun i k => L.div_mem (yL _ _) (HK i)⟩

theorem det_deg {σ : Type} {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ)) (h : ∀ i j, (M i j).totalDegree ≤ 1) : M.det.totalDegree ≤ n := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun τ _ => ?_
  have h1 : (∏ i, M (τ i) i).totalDegree ≤ n := by
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => h _ _).trans ?_)
    simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with e | e <;> rw [e]
  · simpa using h1
  · simpa using h1

/-- the determinant as a linear form of its first row -/
noncomputable def dform {d : ℕ} (R : Fin d → Fin (d + 1) → ℝ) : Dual ℝ (Fin (d + 1) → ℝ) where
  toFun x := (Matrix.of (Fin.cons x R : Fin (d + 1) → Fin (d + 1) → ℝ)).det
  map_add' x y := by
    have := Matrix.det_updateRow_add (Matrix.of (Fin.cons 0 R : Fin (d + 1) → Fin (d + 1) → ℝ)) 0 x y
    have e : ∀ x, (Matrix.of (Fin.cons 0 R : Fin (d + 1) → Fin (d + 1) → ℝ)).updateRow 0 x = Matrix.of (Fin.cons x R : Fin (d + 1) → Fin (d + 1) → ℝ) := fun x => by
      ext i j; refine Fin.cases ?_ (fun i => ?_) i <;> simp [Matrix.updateRow_apply]
    rwa [e, e, e] at this
  map_smul' c x := by
    have := Matrix.det_updateRow_smul (Matrix.of (Fin.cons 0 R : Fin (d + 1) → Fin (d + 1) → ℝ)) 0 c x
    have e : ∀ x, (Matrix.of (Fin.cons 0 R : Fin (d + 1) → Fin (d + 1) → ℝ)).updateRow 0 x = Matrix.of (Fin.cons x R : Fin (d + 1) → Fin (d + 1) → ℝ) := fun x => by
      ext i j; refine Fin.cases ?_ (fun i => ?_) i <;> simp [Matrix.updateRow_apply]
    rwa [e, e] at this

theorem dform_row {d : ℕ} (R : Fin d → Fin (d + 1) → ℝ) (k : Fin d) : dform R (R k) = 0 :=
  Matrix.det_zero_of_row_eq (i := 0) (j := k.succ) (Fin.succ_ne_zero k).symm (by funext j; simp)

theorem dform_ne {d : ℕ} {R : Fin d → Fin (d + 1) → ℝ} {x : Fin (d + 1) → ℝ} (h : LinearIndependent ℝ (Fin.cons x R : Fin (d + 1) → Fin (d + 1) → ℝ)) : dform R x ≠ 0 := by
  have h1 : IsUnit (Matrix.of (Fin.cons x R : Fin (d + 1) → Fin (d + 1) → ℝ)) := (Matrix.linearIndependent_row_iff_isUnit).1 h
  exact ((Matrix.isUnit_iff_isUnit_det _).1 h1).ne_zero

/-- a basis of the span among the vectors -/
theorem pick {ι V : Type} [Finite ι] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (u : ι → V) (Z : Set ι) {n : ℕ} (h : finrank ℝ (Submodule.span ℝ (u '' Z)) = n) :
    ∃ b : Fin n → ι, (∀ k, b k ∈ Z) ∧ LinearIndependent ℝ (u ∘ b) ∧ Submodule.span ℝ (Set.range (u ∘ b)) = Submodule.span ℝ (u '' Z) := by
  obtain ⟨κ, a, ha, hs, hli⟩ := exists_linearIndependent' ℝ fun z : Z => u z
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have e : Set.range (fun z : Z => u z) = u '' Z := by ext; simp
  rw [e] at hs
  have c : Fintype.card κ = n := by rw [← h, ← hs]; exact (finrank_span_eq_card hli).symm
  let f : Fin n ≃ κ := (Fintype.equivFinOfCardEq c).symm
  refine ⟨fun k => a (f k), fun k => (a (f k)).2, hli.comp f f.injective, ?_⟩
  rw [← hs]
  congr 1
  exact f.surjective.range_comp ((fun z : Z => u z) ∘ a)

/-- **The field of the coordinates.** A projectively unique `d`-polytope with `N` vertices has a realization over a field of degree at most `(2d+2)^(d(N-d-1))`.

HAND PROOF. Let `x_i = (1, v_i)`. Choose a basis among the `x_i` and write the other `n = N-d-1` vectors in it. By `scaling`, positive factors of the rows and columns make a set `T` of nonzero entries equal to `1` or `-1`, `T` meets each
column, and factors that keep `T` keep all entries. Choose one entry of `T` in each column; the other `s = dn` entries are the unknowns, and `a` is their value. For each facet `F` choose `d` vertices with independent vectors, and let `a_F(x)`
be the determinant of these columns and `x`. Let `g` be the sum of the squares of all `a_F(x_i)`, `i` in `F`, and of all differences `entry - (1 or -1)` on `T`. Then `g ≥ 0`, its degree is at most `2d+2`, and `g(a) = 0`. The zero `a` is
isolated: at a zero near `a` the forms `a_F`, with signs, are `0` on `F` and positive at the other vertices, so by `near_comb` the columns are a polytope with the same face lattice. The polytope is projectively unique, so a linear bijection
and positive factors of the columns carry one matrix to the other. The basis vectors are in both, so the bijection is diagonal with positive entries. The entries on `T` agree, so all entries agree. By `isolated_degree` the field `ℚ(a)` has
degree at most `(2d+2)^s`, and by `realize` the polytope has a realization over it.
FIDELITY. A step of the printed proof. The printed text cites the bound for isolated zeros with the base `2d+3`; here it is proved with the base `2d+2`. -/
theorem small_field {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hu : ProjectivelyUnique v) :
    ∃ L : IntermediateField ℚ ℝ, FiniteDimensional ℚ L ∧ finrank ℚ L ≤ (2 * d + 2) ^ (d * (Fintype.card ι - d - 1)) ∧ HasRealizationOver v L.toSubfield := by
  classical
  have hs := span_of_affine v hv.1
  -- the basis
  obtain ⟨B, -, Bli, Bsp⟩ := pick (hom v) Set.univ (n := d + 1) (by rw [Set.image_univ, hs, finrank_top, finrank_Eh])
  rw [Set.image_univ, hs] at Bsp
  have Bi : Function.Injective B := fun i j h => Bli.injective (congrArg (hom v) h)
  let bb : Basis (Fin (d + 1)) ℝ (Eh d) := Basis.mk Bli Bsp.ge
  have hbb : ∀ j, bb j = hom v (B j) := fun j => by simp [bb]
  let I' := {i : ι // ¬∃ j, B j = i}
  let c : Fin (d + 1) → I' → ℝ := fun j i => bb.equivFun (hom v i) j
  obtain ⟨T, TE, Tm, ⟨r, s, hr, hsp, hT⟩, Tr⟩ := scaling {p : Fin (d + 1) × I' | c p.1 p.2 ≠ 0} c fun p hp => hp
  -- the coordinates in the normal form
  let Δ : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ) := LinearEquiv.piCongrRight fun j => LinearEquiv.smulOfNeZero ℝ ℝ (r j) (hr j).ne'
  have hΔ : ∀ z j, Δ z j = r j * z j := fun z j => rfl
  let Θ := bb.equivFun.trans Δ
  have hΘ : ∀ z j, Θ z j = r j * bb.equivFun z j := fun z j => rfl
  have ΘB : ∀ k, Θ (hom v (B k)) = Pi.single k (r k) := fun k => by
    funext j
    rw [hΘ, ← hbb, Basis.equivFun_self]
    by_cases h : k = j
    · subst h; simp
    · rw [ite_eq_right h, mul_zero, Pi.single_eq_of_ne (Ne.symm h)]
  let t : ι → ℝ := fun i => if h : ∃ j, B j = i then (r h.choose)⁻¹ else s ⟨i, h⟩
  have tB : ∀ k, t (B k) = (r k)⁻¹ := fun k => by
    have h : ∃ j, B j = B k := ⟨k, rfl⟩
    simp only [t, dite_eq_left h]
    rw [Bi h.choose_spec]
  have tI : ∀ i : I', t i = s i := fun i => (dite_eq_right i.2 : (if h : ∃ j, B j = (i : ι) then (r h.choose)⁻¹ else s ⟨i, h⟩) = _)
  have t0 : ∀ i, 0 < t i := fun i => by
    by_cases h : ∃ j, B j = i
    · obtain ⟨j, rfl⟩ := h; rw [tB]; exact inv_pos.2 (hr j)
    · exact (tI ⟨i, h⟩).symm ▸ hsp _
  let y0 : ι → Fin (d + 1) → ℝ := fun i => t i • Θ (hom v i)
  have y0B : ∀ k, y0 (B k) = Pi.single k 1 := fun k => by
    simp only [y0]
    rw [tB, ΘB, ← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ (hr k).ne']
  have y0I : ∀ (i : I') j, y0 i j = r j * c j i * s i := fun i j => by
    show t i * (r j * c j i) = _
    rw [tI]; ring
  -- the entries that are 1 or -1
  have he : ∀ p : Fin (d + 1) × I', ∃ e : ℚ, p ∈ T → (e : ℝ) = y0 p.2 p.1 := fun p => by
    by_cases hp : p ∈ T
    · have := hT p hp
      rw [← y0I] at this
      rcases eq_or_eq_neg_of_abs_eq this with h | h
      · exact ⟨1, fun _ => by rw [h]; simp⟩
      · exact ⟨-1, fun _ => by rw [h]; simp⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose ε hε using he
  have hJ : ∀ i : I', ∃ j, (j, i) ∈ T := fun i => Tm i <| by
    by_contra hn
    push Not at hn
    have h1 : bb.equivFun (hom v i) = 0 := funext fun j => by simpa [c] using hn j
    have h2 := (LinearEquiv.map_eq_zero_iff _).1 h1
    have h3 := congrArg Prod.fst h2
    simp at h3
  choose J hJ using hJ
  -- the unknowns
  let σ := {p : Fin (d + 1) × I' // p.1 ≠ J p.2}
  have cσ : Fintype.card σ = d * (Fintype.card ι - d - 1) := by
    have c1 : Fintype.card {i : ι // ∃ j, B j = i} = d + 1 := by
      have E0 : Fin (d + 1) ≃ {i : ι // ∃ j, B j = i} := Equiv.ofInjective B Bi
      exact (Fintype.card_congr E0).symm.trans (Fintype.card_fin _)
    have c2 : Fintype.card I' = Fintype.card ι - d - 1 := by
      rw [Fintype.card_subtype_compl, c1]; omega
    let E : σ ≃ Σ i : I', {j : Fin (d + 1) // j ≠ J i} :=
      ⟨fun p => ⟨p.1.2, p.1.1, p.2⟩, fun q => ⟨(q.2.1, q.1), q.2.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr E, Fintype.card_sigma]
    have : ∀ i : I', Fintype.card {j : Fin (d + 1) // j ≠ J i} = d := fun i => by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]; omega
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_univ, c2, smul_eq_mul, mul_comm]
  let a : σ → ℝ := fun p => y0 p.1.2 p.1.1
  let P : ι → Fin (d + 1) → MvPolynomial σ ℚ := fun i j =>
    if h : ∃ k, B k = i then C (if B j = i then 1 else 0) else if hj : j = J ⟨i, h⟩ then C (ε (j, ⟨i, h⟩)) else X ⟨(j, ⟨i, h⟩), hj⟩
  have Pd : ∀ i j, (P i j).totalDegree ≤ 1 := fun i j => by
    simp only [P]
    split_ifs
    · rw [totalDegree_C]; exact Nat.zero_le _
    · rw [totalDegree_C]; exact Nat.zero_le _
    · rw [totalDegree_C]; exact Nat.zero_le _
    · rw [totalDegree_X]
  let Y : (σ → ℝ) → ι → Fin (d + 1) → ℝ := fun x i j => aeval x (P i j)
  have YB : ∀ x k, Y x (B k) = y0 (B k) := fun x k => by
    funext j
    have h : ∃ j, B j = B k := ⟨k, rfl⟩
    rw [y0B]
    simp only [Y, P, dite_eq_left h]
    by_cases hj : j = k
    · subst hj; simp
    · rw [ite_eq_right fun e => hj (Bi e), Pi.single_eq_of_ne hj]; simp
  have YJ : ∀ x (i : I'), Y x i (J i) = y0 i (J i) := fun x i => by
    simp only [Y, P, dite_eq_right i.2]
    rw [dite_eq_left rfl, aeval_C, ← hε (J i, i) (hJ i)]; simp
  have YX : ∀ x (i : I') j (hj : j ≠ J i), Y x i j = x ⟨(j, i), hj⟩ := fun x i j hj => by
    simp only [Y, P, dite_eq_right i.2]
    rw [dite_eq_right hj, aeval_X]
  have Ya : Y a = y0 := by
    funext i
    by_cases h : ∃ j, B j = i
    · obtain ⟨k, rfl⟩ := h; exact YB a k
    · funext j
      by_cases hj : j = J ⟨i, h⟩
      · subst hj; exact YJ a ⟨i, h⟩
      · exact YX a ⟨i, h⟩ j hj
  have Yc : ∀ i j, Continuous fun x => Y x i j := fun i j => by
    have : (fun x => Y x i j) = fun x => eval x (map (algebraMap ℚ ℝ) (P i j)) := funext fun x => by rw [eval_map]; rfl
    rw [this]; exact MvPolynomial.continuous_eval _
  -- the facets
  have hF : ∀ F : Fct v, ∃ R : Fin d → ι, (∀ k, R k ∈ F.1) ∧ LinearIndependent ℝ (hom v ∘ R) ∧ Submodule.span ℝ (Set.range (hom v ∘ R)) = Submodule.span ℝ (hom v '' F.1) := fun F => pick (hom v) F.1 F.2.2
  choose R RF Rli Rsp using hF
  choose h h1 h2 using fun F : Fct v => (face_iff v _).1 F.2.1
  have out : ∀ F : Fct v, ∃ i, i ∉ F.1 := fun F => by
    by_contra hc
    push Not at hc
    exact F.ne_univ v hs (Set.eq_univ_of_forall hc)
  have hpos : ∀ F i, i ∉ F.1 → 0 < h F (hom v i) := fun F i hi => lt_of_le_of_ne (h1 F i) fun e => hi (by rw [h2 F]; exact e.symm)
  let D : Fct v → ι → MvPolynomial σ ℚ := fun F i => (Matrix.of (Fin.cons (P i) fun k => P (R F k) : Fin (d + 1) → Fin (d + 1) → MvPolynomial σ ℚ)).det
  have Dv : ∀ x F i, aeval x (D F i) = dform (fun k => Y x (R F k)) (Y x i) := fun x F i => by
    show _ = (Matrix.of (Fin.cons (Y x i) fun k => Y x (R F k) : Fin (d + 1) → Fin (d + 1) → ℝ)).det
    simp only [D]
    rw [AlgHom.map_det]
    congr 1
    ext k j
    refine Fin.cases ?_ (fun k => ?_) k <;> simp [Y]
  have Dd : ∀ F i, (D F i).totalDegree ≤ d + 1 := fun F i => det_deg _ fun k j => by
    refine Fin.cases ?_ (fun k => ?_) k
    · simpa using Pd i j
    · simpa using Pd (R F k) j
  -- the factor between the determinant form and the facet form
  have hτ : ∀ F, ∃ τ : ℝ, τ ≠ 0 ∧ ∀ z, h F z = τ * dform (fun k => y0 (R F k)) (Θ z) := fun F => by
    obtain ⟨i, hi⟩ := out F
    let δ : Dual ℝ (Eh d) := (dform fun k => y0 (R F k)).comp Θ.toLinearMap
    have δR : ∀ k, δ (hom v (R F k)) = 0 := fun k => by
      have h3 : dform (fun k => y0 (R F k)) (y0 (R F k)) = 0 := dform_row _ k
      have h3 : dform (fun k => y0 (R F k)) (t (R F k) • Θ (hom v (R F k))) = 0 := h3
      rw [map_smul, smul_eq_mul] at h3
      exact (mul_eq_zero.1 h3).resolve_left (t0 _).ne'
    have li : LinearIndependent ℝ fun k => y0 (R F k) := by
      have := ((Rli F).map' Θ.toLinearMap Θ.ker).units_smul fun k => Units.mk0 (t (R F k)) (t0 _).ne'
      exact this
    have δi : δ (hom v i) ≠ 0 := fun h0 => by
      refine dform_ne (R := fun k => y0 (R F k)) (x := y0 i) (linearIndependent_finCons.2 ⟨li, fun hm => ?_⟩) ?_
      · have : Submodule.span ℝ (Set.range fun k => y0 (R F k)) ≤ LinearMap.ker ((h F).comp Θ.symm.toLinearMap) := by
          rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          show h F (Θ.symm (t (R F k) • Θ (hom v (R F k)))) = 0
          rw [map_smul, LinearEquiv.symm_apply_apply, map_smul]
          have h4 : R F k ∈ {i | h F (1, v i) = 0} := by rw [← h2 F]; exact RF F k
          rw [show h F (hom v (R F k)) = 0 from h4, smul_zero]
        have h5 : h F (Θ.symm (t i • Θ (hom v i))) = 0 := this hm
        rw [map_smul, LinearEquiv.symm_apply_apply, map_smul, smul_eq_mul] at h5
        exact (mul_pos (t0 i) (hpos F i hi)).ne' h5
      · show dform (fun k => y0 (R F k)) (t i • Θ (hom v i)) = 0
        rw [map_smul]
        rw [show dform (fun k => y0 (R F k)) (Θ (hom v i)) = 0 from h0, smul_zero]
    have δ0 : δ ≠ 0 := fun e => δi (by rw [e]; rfl)
    obtain ⟨τ, hτ⟩ := form_unique _ F.2.2 δ (h F) δ0 (by
        rw [← Rsp F]
        intro y hy
        have : Submodule.span ℝ (Set.range (hom v ∘ R F)) ≤ LinearMap.ker δ := by
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact δR k
        exact this hy)
      (zero_on_span v F.1 (h F) fun j hj => by rw [h2 F] at hj; exact hj)
    refine ⟨τ, fun e => (hpos F i hi).ne' (by rw [hτ, e, zero_smul]; rfl), fun z => by rw [hτ]; rfl⟩
  choose τ τ0 hτ using hτ
  -- the polynomial
  let g : MvPolynomial σ ℚ := (∑ F : Fct v, ∑ i, if i ∈ F.1 then D F i ^ 2 else 0) + ∑ p : Fin (d + 1) × I', if p ∈ T then (P p.2 p.1 - C (ε p)) ^ 2 else 0
  have gd : g.totalDegree ≤ 2 * d + 2 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine totalDegree_finsetSum_le fun F _ => totalDegree_finsetSum_le fun i _ => ?_
      split_ifs
      · refine (totalDegree_pow _ _).trans ?_
        have := Dd F i; omega
      · simp
    · refine totalDegree_finsetSum_le fun p _ => ?_
      split_ifs
      · refine (totalDegree_pow _ _).trans ?_
        have := (totalDegree_sub (P p.2 p.1) (C (ε p))).trans (max_le (Pd _ _) (by rw [totalDegree_C]; exact Nat.zero_le _))
        omega
      · simp
  have gv : ∀ x : σ → ℝ, aeval x g = (∑ F : Fct v, ∑ i, if i ∈ F.1 then dform (fun k => Y x (R F k)) (Y x i) ^ 2 else 0) + ∑ p : Fin (d + 1) × I', if p ∈ T then (Y x p.2 p.1 - ε p) ^ 2 else 0 := fun x => by
    simp only [g, map_add, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [map_pow, Dv]
      · simp
    · refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · simp [Y]
      · simp
  have n1 : ∀ x F i, 0 ≤ if i ∈ F.1 then dform (fun k => Y x (R F k)) (Y x i) ^ 2 else 0 := fun x F i => by split_ifs <;> positivity
  have n2 : ∀ x (p : Fin (d + 1) × I'), 0 ≤ if p ∈ T then (Y x p.2 p.1 - ε p) ^ 2 else 0 := fun x p => by split_ifs <;> positivity
  have gpos : ∀ x : σ → ℝ, 0 ≤ aeval x g := fun x => by
    rw [gv]; exact add_nonneg (Finset.sum_nonneg fun F _ => Finset.sum_nonneg fun i _ => n1 x F i) (Finset.sum_nonneg fun p _ => n2 x p)
  have g0 : ∀ x : σ → ℝ, aeval x g = 0 ↔ (∀ F i, i ∈ F.1 → dform (fun k => Y x (R F k)) (Y x i) = 0) ∧ ∀ p ∈ T, Y x p.2 p.1 = ε p := fun x => by
    rw [gv, add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun F _ => Finset.sum_nonneg fun i _ => n1 x F i) (Finset.sum_nonneg fun p _ => n2 x p),
      Finset.sum_eq_zero_iff_of_nonneg fun F _ => Finset.sum_nonneg fun i _ => n1 x F i, Finset.sum_eq_zero_iff_of_nonneg fun p _ => n2 x p]
    refine and_congr ⟨fun H F i hi => ?_, fun H F _ => Finset.sum_eq_zero fun i _ => ?_⟩ ⟨fun H p hp => ?_, fun H p _ => ?_⟩
    · have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => n1 x F i).1 (H F (Finset.mem_univ _)) i (Finset.mem_univ _)
      rw [ite_eq_left hi] at this; exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    · split_ifs with hi
      · rw [H F i hi]; ring
      · rfl
    · have := H p (Finset.mem_univ _)
      rw [ite_eq_left hp] at this; exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this)
    · split_ifs with hp
      · rw [H p hp]; ring
      · rfl
  have ga : aeval a g = 0 := by
    rw [g0, Ya]
    refine ⟨fun F i hi => ?_, fun p hp => (hε p hp).symm⟩
    have h3 := hτ F (hom v i)
    have h4 : i ∈ {i | h F (1, v i) = 0} := by rw [← h2 F]; exact hi
    rw [show h F (hom v i) = 0 from h4] at h3
    show dform (fun k => y0 (R F k)) (t i • Θ (hom v i)) = 0
    rw [map_smul, (mul_eq_zero.1 h3.symm).resolve_left (τ0 F), smul_zero]
  -- isolation
  let y : (σ → ℝ) → ι → Eh d := fun x i => (t i)⁻¹ • Θ.symm (Y x i)
  have ya : y a = hom v := funext fun i => by
    simp only [y]
    rw [Ya]
    show (t i)⁻¹ • Θ.symm (t i • Θ (hom v i)) = _
    rw [map_smul, LinearEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ (t0 i).ne', one_smul]
  have Θy : ∀ x i, Θ (y x i) = (t i)⁻¹ • Y x i := fun x i => by
    simp only [y]; rw [map_smul, LinearEquiv.apply_symm_apply]
  have yB : ∀ x k, y x (B k) = hom v (B k) := fun x k => by rw [← ya]; simp only [y]; rw [YB, Ya]
  have Yc' : ∀ i, Continuous fun x => Y x i := fun i => continuous_pi (Yc i)
  have yc : Continuous y := continuous_pi fun i => ((LinearMap.continuous_of_finiteDimensional Θ.symm.toLinearMap).comp (Yc' i)).const_smul (t i)⁻¹
  have dc : ∀ F i, Continuous fun x => τ F * dform (fun k => Y x (R F k)) (Θ (y x i)) := fun F i => by
    refine continuous_const.mul ?_
    show Continuous fun x => (Matrix.of (Fin.cons (Θ (y x i)) fun k => Y x (R F k) : Fin (d + 1) → Fin (d + 1) → ℝ)).det
    refine Continuous.matrix_det (continuous_matrix fun k j => ?_)
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Matrix.of_apply, Fin.cons_zero, Θy, Pi.smul_apply]
      exact continuous_const.mul (Yc i j)
    · simpa using Yc (R F k) j
  have ev1 : ∀ᶠ x in 𝓝 a, ∀ F : Fct v, ∀ i, i ∉ F.1 → 0 < τ F * dform (fun k => Y x (R F k)) (Θ (y x i)) := by
    rw [Filter.eventually_all]; intro F
    rw [Filter.eventually_all]; intro i
    by_cases hi : i ∈ F.1
    · exact Filter.Eventually.of_forall fun _ h => absurd hi h
    · refine ((dc F i).continuousAt.eventually (lt_mem_nhds (a := 0) ?_)).mono fun x hx _ => hx
      show 0 < τ F * dform (fun k => Y a (R F k)) (Θ (y a i))
      rw [ya, Ya, ← hτ]; exact hpos F i hi
  have nc := (yc.continuousAt (x := a)).eventually (by rw [ya]; exact near_comb v hv)
  have iso : ∀ᶠ x : σ → ℝ in 𝓝 a, aeval x g = 0 → x = a := by
    filter_upwards [ev1, nc] with x p1 p2 hx
    obtain ⟨x1, x2⟩ := (g0 x).1 hx
    obtain ⟨w, k, hw, wp, wc⟩ := p2 (fun F => τ F • (dform fun k => Y x (R F k)).comp Θ.toLinearMap) (by
        rw [eq_top_iff, ← Bsp]
        refine Submodule.span_mono ?_
        rintro _ ⟨j, rfl⟩
        exact ⟨B j, yB x j⟩) fun F i => by
      show 0 ≤ τ F * dform (fun k => Y x (R F k)) (Θ (y x i)) ∧ (τ F * dform (fun k => Y x (R F k)) (Θ (y x i)) = 0 ↔ i ∈ F.1)
      by_cases hi : i ∈ F.1
      · have : τ F * dform (fun k => Y x (R F k)) (Θ (y x i)) = 0 := by rw [Θy, map_smul, x1 F i hi, smul_zero, mul_zero]
        exact ⟨this.ge, iff_of_true this hi⟩
      · exact ⟨(p1 F i hi).le, iff_of_false (p1 F i hi).ne' hi⟩
    obtain ⟨G, m, hG⟩ := hu ι w wp (Equiv.refl ι) wc
    let u : ι → ℝ := fun i => k i * (m i)⁻¹
    have u0 : ∀ i, 0 < u i := fun i => mul_pos (hw i).1 (inv_pos.2 (hG i).1)
    have hyG : ∀ i, y x i = u i • G (hom v i) := fun i => by
      rw [show G (hom v i) = m i • hom w i from (hG i).2, smul_smul, mul_assoc, inv_mul_cancel₀ (hG i).1.ne', mul_one]
      exact (hw i).2
    -- the map in the coordinates is diagonal
    let G' : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) := Θ.toLinearMap ∘ₗ G.toLinearMap ∘ₗ Θ.symm.toLinearMap
    have YG : ∀ i, Y x i = u i • G' (y0 i) := fun i => by
      have h3 : Θ (y x i) = Θ (u i • G (hom v i)) := by rw [hyG]
      rw [Θy, map_smul] at h3
      show _ = u i • Θ (G (Θ.symm (t i • Θ (hom v i))))
      rw [map_smul, LinearEquiv.symm_apply_apply, map_smul, map_smul, smul_comm, ← h3, smul_smul, mul_inv_cancel₀ (t0 i).ne', one_smul]
    have Gd : ∀ j, G' (Pi.single j 1) = (u (B j))⁻¹ • Pi.single j 1 := fun j => by
      have h3 := YG (B j)
      rw [YB, y0B] at h3
      rw [h3, smul_smul, inv_mul_cancel₀ (u0 _).ne', one_smul, ← h3]
    have Gz : ∀ z j, G' z j = (u (B j))⁻¹ * z j := fun z j => by
      conv_lhs => rw [pi_eq_sum_univ' z, map_sum]
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · rw [map_smul, Gd]; simp; ring
      · intro l _ hl
        rw [map_smul, Gd]; simp [Pi.single_eq_of_ne (Ne.symm hl)]
      · simp
    have Yx : ∀ i j, Y x i j = (u (B j))⁻¹ * u i * y0 i j := fun i j => by
      rw [YG i, Pi.smul_apply, Gz, smul_eq_mul]; ring
    have y00 : ∀ p : Fin (d + 1) × I', c p.1 p.2 ≠ 0 → y0 p.2 p.1 ≠ 0 := fun p hp => by
      rw [y0I]; exact mul_ne_zero (mul_ne_zero (hr _).ne' hp) (hsp _).ne'
    have key := Tr (fun j => (u (B j))⁻¹) (fun i => u i) (fun j => inv_pos.2 (u0 _)) (fun i => u0 _) fun p hp => by
      have h3 := x2 p hp
      rw [hε p hp, Yx] at h3
      exact mul_right_cancel₀ (y00 p (TE hp)) (by rw [h3, one_mul])
    funext p
    obtain ⟨⟨j, i⟩, hj⟩ := p
    rw [← YX x i j hj, Yx]
    show _ = y0 i j
    by_cases hc : c j i = 0
    · rw [y0I, hc]; ring
    · rw [show (u (B j))⁻¹ * u i = 1 from key (j, i) hc, one_mul]
  obtain ⟨fd, bd⟩ := isolated_degree (e := 2 * d + 2) (by omega) g gd gpos ga iso
  refine ⟨IntermediateField.adjoin ℚ (Set.range a), fd, by rw [← cσ]; exact bd, ?_⟩
  refine realize hv _ Θ t0 (y := y0) (fun i => rfl) fun i j => ?_
  show y0 i j ∈ IntermediateField.adjoin ℚ (Set.range a)
  by_cases h : ∃ k, B k = i
  · obtain ⟨k, rfl⟩ := h
    rw [y0B, Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · by_cases hj : j = J ⟨i, h⟩
    · subst hj
      rw [← hε (J ⟨i, h⟩, ⟨i, h⟩) (hJ _)]
      exact SubfieldClass.ratCast_mem _ _
    · exact IntermediateField.subset_adjoin _ _ ⟨⟨(j, ⟨i, h⟩), hj⟩, rfl⟩

/-- **A sharper form.** Let `v` be the list of the `N` vertices of a projectively unique `d`-polytope. There is a subfield `K` of `ℝ`, of finite degree over `ℚ`, such that `v` has a realization over a subfield `L` of `ℝ` if and only if
`K ≤ L`; and the degree of `K` is at most `(2d+2)^(d(N-d-1))`.

HAND PROOF. By `Strength.least_field` the least field `K` exists. By `small_field` the polytope has a realization over a field `L` of degree at most the bound. So `K ≤ L`, and `[K : ℚ] ≤ [L : ℚ]`.
FIDELITY. This is stronger than the printed proposition: the base is `2d+2` and not `2d+3`. -/
theorem least_field_degree {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hu : ProjectivelyUnique v) :
    ∃ K : Subfield ℝ, FiniteDimensional ℚ K ∧ (∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) ∧ finrank ℚ K ≤ (2 * d + 2) ^ (d * (Fintype.card ι - d - 1)) := by
  obtain ⟨K, K1, K2⟩ := Strength.least_field v hv hu
  obtain ⟨L, L1, L2, L3⟩ := small_field v hv hu
  refine ⟨K, K1, K2, le_trans ?_ L2⟩
  have hKL := (K2 _).1 L3
  let f : K →+* L := Subfield.inclusion hKL
  exact LinearMap.finrank_le_finrank_of_injective (f := f.toRatAlgHom.toLinearMap) f.injective

/-- **The printed proposition.** Let `P` be a projectively unique `d`-polytope with `N` vertices. Then the degree over `ℚ` of the least field of realization of `P` is at most `(2d+3)^(d(N-d-1))`.

HAND PROOF. `least_field_degree` and `2d+2 ≤ 2d+3`.
FIDELITY. The same as the printed words. The least field is given by its definition (`HasRealizationOver v L ↔ K ≤ L` for each subfield `L` of `ℝ`), which determines it. The exponent uses the subtraction of natural numbers; this changes
nothing, because a `d`-polytope has at least `d+1` vertices. The statement holds for each `d`, also for `d = 0`. The finite degree of `K` is part of the conclusion, so the number `finrank` is the degree. -/
theorem least_field_degree_printed {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hu : ProjectivelyUnique v) :
    ∃ K : Subfield ℝ, FiniteDimensional ℚ K ∧ (∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) ∧ finrank ℚ K ≤ (2 * d + 3) ^ (d * (Fintype.card ι - d - 1)) := by
  obtain ⟨K, K1, K2, K3⟩ := least_field_degree v hv hu
  exact ⟨K, K1, K2, K3.trans (Nat.pow_le_pow_left (by omega) _)⟩

/-- **Dimension 4.** Let `K` be the least field of realization of a projectively unique 4-polytope with `N` vertices. Then `[K : ℚ] ≤ 11^(4(N-5))`. So `N ≥ 5 + log [K : ℚ] / (4 log 11)`.

HAND PROOF. The first part is the proposition for `d = 4`; the least field is unique. For the second part take logarithms; `N ≥ 5`, because the vectors `(1, p_i)` span a space of dimension 5.
FIDELITY. The same as the printed words. -/
theorem vertices_ge {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hu : ProjectivelyUnique v) (K : Subfield ℝ) (hK : ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) :
    finrank ℚ K ≤ 11 ^ (4 * (Fintype.card ι - 5)) ∧ 5 + Real.log (finrank ℚ K) / (4 * Real.log 11) ≤ Fintype.card ι := by
  obtain ⟨K', K1, K2, K3⟩ := least_field_degree_printed v hv hu
  obtain rfl : K' = K := le_antisymm ((K2 K).1 ((hK K).2 le_rfl)) ((hK K').1 ((K2 K').2 le_rfl))
  have h1 : finrank ℚ K' ≤ 11 ^ (4 * (Fintype.card ι - 5)) := by
    have e : Fintype.card ι - 4 - 1 = Fintype.card ι - 5 := by omega
    rw [e] at K3; simpa using K3
  refine ⟨h1, ?_⟩
  have hN : 5 ≤ Fintype.card ι := by
    have h2 := finrank_range_le_card (R := ℝ) (hom v)
    rw [Set.finrank, span_of_affine v hv.1, finrank_top, finrank_Eh] at h2
    omega
  have h0 : 0 < finrank ℚ K' := finrank_pos
  have l0 : 0 < Real.log 11 := Real.log_pos (by norm_num)
  have h2 : Real.log (finrank ℚ K') ≤ (4 * (Fintype.card ι - 5) : ℕ) * Real.log 11 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h1)
  have h3 : Real.log (finrank ℚ K') / (4 * Real.log 11) ≤ (Fintype.card ι : ℝ) - 5 := by
    rw [div_le_iff₀ (by positivity)]
    refine h2.trans (le_of_eq ?_)
    push_cast [Nat.cast_sub hN]; ring
  linarith

end partB

end UniquePolytopes.Degree
