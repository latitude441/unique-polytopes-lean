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
# Linear maps that move given vectors along one general direction

=== HAND PROOF
Take a basis x_p among the x_i and let c_ip be the coordinates of x_i. Let d = sum z_p x_p with: z_p != 0; c_iq z_p != c_ip z_q for p != q and c_iq != 0; and Q_ij(z) != 0 for the quadratic form
Q_ij(z) = z_p z_q (u_p w_q - u_q w_p) + z_q z_r (u_q w_r - u_r w_q) + z_r z_p (u_r w_p - u_p w_r), u = 1/c_i, w = 1/c_j, if its first coefficient is not 0. These are finitely many nonzero polynomials in z, so such a z exists (`exists_generic`, `generic`).
Let g x_i = k_i (x_i + s_i d). Compute the coordinate p of g x_i in two ways: c_ip (k_p - k_i) = m_i z_p for all i and p, where m_i = k_i s_i - sum_q c_iq k_q s_q. (*)
Claim: all m_i are 0. Let m_i != 0. By (*) all c_ip are != 0, and x_i is not in the basis.
Case 1: some other x_j outside the basis has m_j = 0. Two coordinates c_jp, c_jq are not 0, because x_j is not proportional to x_p. (*) for j gives k_p = k_q; (*) for i at p and q then gives c_iq z_p = c_ip z_q, a contradiction.
Case 2: some other x_j outside the basis has m_j != 0. By (*) for i and j, (k_i - k_j) + m_i z_t / c_it - m_j z_t / c_jt = 0 for every coordinate t. For three coordinates p, q, r the determinant of this system gives m_i Q_ij(z) = 0. The coordinates p, q with first coefficient != 0 exist because x_i and x_j are not proportional. A contradiction.
Case 3: x_i is the only vector outside the basis. Then there are dim E + 1 vectors, and each relation is a multiple of x_i - sum c_ip x_p, which has no zero coefficient. This case is excluded by the hypothesis.
So all m_i = 0. By (*) k_p = k_i if c_ip != 0, so k_i s_i = sum_q c_iq k_q s_q = k_i sum_q c_iq s_q, and s is the restriction of the form f with f(x_p) = s_p. QED.
The numbers k_i may be different on different components (joins, pyramids). This does no harm, because the conclusion is on s only.

=== STATEMENTS
* lin_of_map : Let finitely many vectors x_i span a real space E of dimension at least 3, none of them 0 and no two of them proportional. Let their number be different from dim E + 1, or let there be a linear relation between them, not all of its coefficients 0, that has a coefficient 0. Let finitely many linear forms be given. Then there is a vector D, not 0 and not a zero of any given form that is not the zero form, with this property: if a linear map g and numbers k_i != 0 and s_i satisfy g x_i = k_i (x_i + s_i D) for all i, then there is a linear form f with s_i = f(x_i) for all i.
* exists_generic : finitely many nonzero polynomials have a common point where none of them is 0
* generic : a vector that is general for finitely many forms and for the quadratic conditions of finitely many coordinate vectors

=== FIDELITY
Pure linear algebra over R. The hypothesis on the number of vectors cannot be left out: for dim E + 1 vectors with a relation without a coefficient 0 the conclusion is false.
-/

open Module

namespace PT4.LinB

/-! ## 1. General vectors -/

/-- finitely many polynomials: there is a point where no nonzero one of them is 0 -/
theorem exists_generic {κ T : Type} [Finite T] (P : T → MvPolynomial κ ℝ) :
    ∃ y : κ → ℝ, ∀ a, P a ≠ 0 → MvPolynomial.eval y (P a) ≠ 0 := by
  classical
  have : Fintype T := Fintype.ofFinite T
  let Q : MvPolynomial κ ℝ := ∏ a ∈ Finset.univ.filter (fun a => P a ≠ 0), P a
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun a ha => (Finset.mem_filter.1 ha).2
  obtain ⟨y, hy⟩ : ∃ y, MvPolynomial.eval y Q ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (MvPolynomial.funext fun y => by rw [h y, map_zero])
  refine ⟨y, fun a ha h0 => hy ?_⟩
  show MvPolynomial.eval y (∏ a ∈ Finset.univ.filter (fun a => P a ≠ 0), P a) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩) h0

/-- the quadratic condition for three coordinates p, q, r: the determinant of the rows (1, u t * z t, w t * z t), t = p, q, r -/
def Qd {κ : Type} (u w z : κ → ℝ) (p q r : κ) : ℝ :=
  z p * z q * (u p * w q - u q * w p) + z q * z r * (u q * w r - u r * w q) + z r * z p * (u r * w p - u p * w r)

/-- a vector that is general for finitely many forms and for the quadratic conditions of finitely many coordinate vectors -/
theorem generic {κ A N E : Type} [Fintype κ] [Finite A] [Finite N] [AddCommGroup E] [Module ℝ E] (B : Basis κ ℝ E) (φ : A → Dual ℝ E) (u : N → κ → ℝ) :
    ∃ d : E, (∀ a, φ a ≠ 0 → φ a d ≠ 0) ∧
      ∀ i j p q r, r ≠ p → r ≠ q → u i p * u j q ≠ u i q * u j p → Qd (u i) (u j) (B.repr d) p q r ≠ 0 := by
  classical
  let P : A ⊕ (N × N × κ × κ × κ) → MvPolynomial κ ℝ
    | .inl a => ∑ c, MvPolynomial.C (φ a (B c)) * MvPolynomial.X c
    | .inr (i, j, p, q, r) => MvPolynomial.X p * MvPolynomial.X q * MvPolynomial.C (u i p * u j q - u i q * u j p) +
        MvPolynomial.X q * MvPolynomial.X r * MvPolynomial.C (u i q * u j r - u i r * u j q) +
        MvPolynomial.X r * MvPolynomial.X p * MvPolynomial.C (u i r * u j p - u i p * u j r)
  have e1 : ∀ a y, MvPolynomial.eval y (P (.inl a)) = φ a (∑ c, y c • B c) := by
    intro a y
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have e2 : ∀ i j p q r y, MvPolynomial.eval y (P (.inr (i, j, p, q, r))) = Qd (u i) (u j) y p q r := by
    intro i j p q r y
    simp only [P, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Qd]
  obtain ⟨y, hy⟩ := exists_generic P
  refine ⟨∑ c, y c • B c, fun a ha => ?_, fun i j p q r h1 h2 h3 => ?_⟩
  · rw [← e1]
    refine hy (Sum.inl a) fun h0 => ha ?_
    apply LinearMap.ext; intro z
    have := e1 a (B.repr z)
    rw [h0, map_zero, B.sum_repr] at this
    rw [← this]; rfl
  · have hr : (B.repr (∑ c, y c • B c) : κ → ℝ) = y := by
      funext c; rw [B.repr_sum_self]
    rw [hr, ← e2]
    refine hy (Sum.inr (i, j, p, q, r)) fun h0 => h3 ?_
    have := e2 i j p q r (fun c => if c = r then 0 else 1)
    rw [h0, map_zero] at this
    simp only [Qd, ite_eq_right h1.symm, ite_eq_right h2.symm, ite_true] at this
    linarith

/-! ## 2. The linear maps with g x_i in the span of x_i and a general vector d -/

/-- **Main algebra.** Let the vectors x_i span E, dim E >= 3, no two of them proportional, and let their number be different from dim E + 1 (or let there be a relation with a zero coefficient). For a general
vector d (also general for finitely many given forms): if a linear map g has g x_i = k_i (x_i + s_i d) with k_i != 0 for all i, then s_i is a linear function of x_i. -/
theorem lin_of_map {ι A E : Type} [Fintype ι] [Finite A] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (x : ι → E)
    (hs : Submodule.span ℝ (Set.range x) = ⊤) (h0 : ∀ i, x i ≠ 0) (h2 : ∀ i j, i ≠ j → ∀ c : ℝ, x j ≠ c • x i) (hD : 3 ≤ finrank ℝ E)
    (hN : Fintype.card ι ≠ finrank ℝ E + 1 ∨ ∃ l : ι → ℝ, (∃ i, l i ≠ 0) ∧ (∃ i, l i = 0) ∧ ∑ i, l i • x i = 0) (φ : A → Dual ℝ E) :
    ∃ d : E, d ≠ 0 ∧ (∀ a, φ a ≠ 0 → φ a d ≠ 0) ∧ ∀ (g : E →ₗ[ℝ] E) (k s : ι → ℝ), (∀ i, k i ≠ 0 ∧ g (x i) = k i • (x i + s i • d)) →
      ∃ f : Dual ℝ E, ∀ i, f (x i) = s i := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ x
  have : Fintype κ := Fintype.ofInjective a ha
  let B : Basis κ ℝ E := Basis.mk hli (by rw [hsp, hs])
  have hB : ∀ c, B c = x (a c) := fun c => by simp [B]
  have hcκ : finrank ℝ E = Fintype.card κ := finrank_eq_card_basis B
  let c : ι → κ → ℝ := fun i p => B.repr (x i) p
  have hx : ∀ i, x i = ∑ p, c i p • x (a p) := fun i => by
    conv_lhs => rw [← B.sum_repr (x i)]
    exact Finset.sum_congr rfl fun p _ => by rw [hB]
  let ψ : A ⊕ (κ ⊕ (ι × κ × κ)) → Dual ℝ E
    | .inl a => φ a
    | .inr (.inl p) => B.coord p
    | .inr (.inr (i, p, q)) => c i q • B.coord p - c i p • B.coord q
  obtain ⟨d, hd1, hd2⟩ := generic B ψ (fun (i : ι) p => (c i p)⁻¹)
  let z : κ → ℝ := fun p => B.repr d p
  have hz : ∀ p, z p ≠ 0 := fun p => by
    refine hd1 (.inr (.inl p)) fun h => ?_
    have h1 : B.coord p (B p) = 0 := by rw [show B.coord p = 0 from h]; rfl
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  have hz2 : ∀ i p q, p ≠ q → c i q ≠ 0 → c i q * z p - c i p * z q ≠ 0 := fun i p q hpq hq => by
    refine hd1 (.inr (.inr (i, p, q))) fun h => ?_
    have h1 : (c i q • B.coord p - c i p • B.coord q) (B p) = 0 := by rw [show c i q • B.coord p - c i p • B.coord q = 0 from h]; rfl
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, Basis.coord_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hpq.symm, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, sub_zero] at h1
    exact hq h1
  have hκ : 0 < Fintype.card κ := by omega
  obtain ⟨p₀⟩ := Fintype.card_pos_iff.1 hκ
  refine ⟨d, fun h => hz p₀ (by show B.repr d p₀ = 0; rw [h, map_zero]; rfl), fun a ha => hd1 (.inl a) ha, fun g k s h => ?_⟩
  -- the coordinates of g x_i
  let M : κ → ℝ := fun p => k (a p) * s (a p)
  let μ : ι → ℝ := fun i => k i * s i - ∑ q, c i q * M q
  have hg : ∀ i, g (x i) = ∑ p, (c i p * k (a p)) • B p + (∑ q, c i q * M q) • d := by
    intro i
    conv_lhs => rw [hx i, map_sum]
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, (h (a p)).2, hB, smul_smul, smul_add, smul_smul, mul_assoc]
  have key : ∀ i p, c i p * (k (a p) - k i) = μ i * z p := by
    intro i p
    have e1 : B.repr (g (x i)) p = c i p * k (a p) + (∑ q, c i q * M q) * z p := by
      rw [hg i, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, B.repr_sum_self]
    have e2 : B.repr (g (x i)) p = k i * (c i p + s i * z p) := by
      rw [(h i).2, map_smul, map_add, map_smul, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [e1] at e2
    simp only [μ]
    linear_combination e2
  have hμ : ∀ i, μ i = 0 := by
    intro i
    by_contra hi
    have hfull : ∀ p, c i p ≠ 0 := fun p h => by
      have := key i p
      rw [h, zero_mul] at this
      exact (mul_ne_zero hi (hz p)) this.symm
    have hia : i ∉ Set.range a := by
      rintro ⟨p, rfl⟩
      have := key (a p) p
      rw [sub_self, mul_zero] at this
      exact (mul_ne_zero hi (hz p)) this.symm
    by_cases hj : ∃ j, j ≠ i ∧ j ∉ Set.range a
    · obtain ⟨j, hji, hja⟩ := hj
      by_cases hμj : μ j = 0
      · -- two elements of the support of x_j
        obtain ⟨p, hp⟩ : ∃ p, c j p ≠ 0 := by
          by_contra hc
          push Not at hc
          exact h0 j (by rw [hx j]; exact Finset.sum_eq_zero fun p _ => by rw [hc p, zero_smul])
        obtain ⟨q, hq, hqp⟩ : ∃ q, c j q ≠ 0 ∧ q ≠ p := by
          by_contra hc
          push Not at hc
          refine h2 (a p) j (fun h => hja ⟨p, h⟩) (c j p) ?_
          conv_lhs => rw [hx j]
          exact Finset.sum_eq_single p (fun q _ hq => by
            have : c j q = 0 := by by_contra h'; exact hq (hc q h')
            rw [this, zero_smul]) fun h => absurd (Finset.mem_univ _) h
        have k1 := key j p
        have k2 := key j q
        rw [hμj, zero_mul] at k1 k2
        have k3 := (mul_eq_zero.1 k1).resolve_left hp
        have k4 := (mul_eq_zero.1 k2).resolve_left hq
        have k5 := key i p
        have k6 := key i q
        have : μ i * (c i q * z p - c i p * z q) = 0 := by
          linear_combination (-(c i q)) * k5 + (c i p) * k6 + (c i p * c i q) * (k3 - k4)
        exact (mul_ne_zero hi (hz2 i p q hqp.symm (hfull q))) this
      · have hfj : ∀ p, c j p ≠ 0 := fun p h => by
          have := key j p
          rw [h, zero_mul] at this
          exact (mul_ne_zero hμj (hz p)) this.symm
        obtain ⟨p, q, hpq⟩ : ∃ p q, (c i p)⁻¹ * (c j q)⁻¹ ≠ (c i q)⁻¹ * (c j p)⁻¹ := by
          by_contra hc
          push Not at hc
          refine h2 i j hji.symm (c j p₀ * (c i p₀)⁻¹) ?_
          conv_lhs => rw [hx j]
          conv_rhs => rw [hx i, Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [smul_smul]
          congr 1
          have h1 := hc p₀ q
          have g1 := hfull p₀
          have g2 := hfull q
          have g3 := hfj p₀
          have g4 := hfj q
          field_simp at h1 ⊢
          linarith
        obtain ⟨r, hrp, hrq⟩ : ∃ r, r ≠ p ∧ r ≠ q := by
          have h3 : ({p, q} : Finset κ).card < (Finset.univ : Finset κ).card := by
            refine lt_of_le_of_lt Finset.card_le_two ?_
            rw [Finset.card_univ]; omega
          obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card h3
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          exact ⟨r, hr.1, hr.2⟩
        have hQ := hd2 i j p q r hrp hrq hpq
        have row : ∀ t, (k i - k j) + μ i * ((c i t)⁻¹ * z t) - μ j * ((c j t)⁻¹ * z t) = 0 := by
          intro t
          have g1 := hfull t
          have g2 := hfj t
          have h1 := key i t
          have h3 := key j t
          have h4 : k (a t) - k i = μ i * ((c i t)⁻¹ * z t) := by
            field_simp; linarith
          have h5 : k (a t) - k j = μ j * ((c j t)⁻¹ * z t) := by
            field_simp; linarith
          linarith
        have : μ i * Qd (fun p => (c i p)⁻¹) (fun p => (c j p)⁻¹) (B.repr d) p q r = 0 := by
          have rp := row p
          have rq := row q
          have rr := row r
          simp only [Qd]
          show μ i * (z p * z q * ((c i p)⁻¹ * (c j q)⁻¹ - (c i q)⁻¹ * (c j p)⁻¹) + z q * z r * ((c i q)⁻¹ * (c j r)⁻¹ - (c i r)⁻¹ * (c j q)⁻¹) +
            z r * z p * ((c i r)⁻¹ * (c j p)⁻¹ - (c i p)⁻¹ * (c j r)⁻¹)) = 0
          linear_combination ((c j q)⁻¹ * z q - (c j r)⁻¹ * z r) * rp + ((c j r)⁻¹ * z r - (c j p)⁻¹ * z p) * rq + ((c j p)⁻¹ * z p - (c j q)⁻¹ * z q) * rr
        exact (mul_ne_zero hi hQ) this
    · -- x_i is the only vector that is not in the basis
      push Not at hj
      rcases hN with hN | ⟨l, ⟨i1, hi1⟩, ⟨i2, hi2⟩, hl⟩
      · apply hN
        have e : (Finset.univ : Finset ι) = insert i (Finset.univ.map ⟨a, ha⟩) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, true_and, true_iff]
          by_cases h : j = i
          · exact Or.inl h
          · exact Or.inr (hj j h)
        rw [← Finset.card_univ, e, Finset.card_insert_of_notMem, Finset.card_map, Finset.card_univ, hcκ]
        simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
        exact hia
      · have e : (Finset.univ : Finset ι) = insert i (Finset.univ.map ⟨a, ha⟩) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, true_and, true_iff]
          by_cases h : j = i
          · exact Or.inl h
          · exact Or.inr (hj j h)
        have hni : i ∉ (Finset.univ.map ⟨a, ha⟩ : Finset ι) := by
          simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
          exact hia
        have hc : ∀ p, l i * c i p + l (a p) = 0 := by
          intro p
          have h3 : ∑ p, (l i * c i p + l (a p)) • B p = 0 := by
            rw [← hl, e, Finset.sum_insert hni, Finset.sum_map]
            conv_rhs => rw [hx i, Finset.smul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun p _ => by rw [add_smul, smul_smul, hB]; rfl
          exact Fintype.linearIndependent_iff.1 B.linearIndependent _ h3 p
        have hl0 : ∀ j, l j = 0 := by
          have hli0 : l i = 0 := by
            by_cases h : i2 = i
            · rw [← h]; exact hi2
            · obtain ⟨p, hp⟩ := hj i2 h
              have := hc p
              rw [hp, hi2, add_zero] at this
              exact (mul_eq_zero.1 this).resolve_right (hfull p)
          intro j
          by_cases h : j = i
          · rw [h]; exact hli0
          · obtain ⟨p, hp⟩ := hj j h
            have := hc p
            rw [hp, hli0, zero_mul, zero_add] at this
            exact this
        exact hi1 (hl0 i1)
  -- the linear function
  refine ⟨B.constr ℝ fun p => s (a p), fun i => ?_⟩
  have e1 : B.constr ℝ (fun p => s (a p)) (x i) = ∑ p, c i p * s (a p) := by
    rw [Basis.constr_apply_fintype]
    exact Finset.sum_congr rfl fun p _ => by rw [smul_eq_mul]; rfl
  rw [e1]
  apply mul_left_cancel₀ (h i).1
  have e2 : k i * s i = ∑ q, c i q * M q := by have := hμ i; simp only [μ] at this; linarith
  rw [e2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h3 := key i p
  rw [hμ i, zero_mul] at h3
  simp only [M]
  linear_combination (-(s (a p))) * h3

end PT4.LinB

