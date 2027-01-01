/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SignPatterns.Critical

@[expose] public section

/-!
# Hand proof and fidelity statement

The number of the strict sign patterns of real polynomials. This is a bound of the type of the theorem of Warren (H. E. Warren, Lower bounds for approximation by nonlinear manifolds, Trans. Amer. Math. Soc. 133 (1968), 167-178), with a larger constant and an elementary proof. It is a step of the proof of the theorem of Alon in `Library/SignPatterns/AlonBound.lean`.

=== HAND PROOF
Let P_e (e in a set of m indices) be polynomials of degree at most D ≥ 1 in n variables. Let X be a finite set of points where no P_e is 0, and let different points of X have different signs at some P_e.

independent. Let c_e be the coefficients of a linear form for each e, and let P'_e = P_e + c_e·x. Let S be a set of k indices and e_0 in S. Suppose that P'_e(y)² = u_e for all e in S and that the numbers L_e are the coefficients of a linear relation between the gradients of the P'_e at y (e in S), with L_{e_0} ≠ 0; after division L_{e_0} = 1. The relation gives c_{e_0} as a polynomial in y, in the other L_e and in the other c_e. So the k(n+1) numbers c_e and u_e (e in S) are polynomials in n + (k-1) + (k-1)n = k(n+1) - 1 variables. By `image_small` some polynomial that is not 0 is 0 at all these c, u.

few. Let the Q_e have degree at most D and let S be a set of k indices. The map (y, L) ↦ (y + sum over S of L_e Q_e(y) grad Q_e(y), (Q_e(y)²)_{e in S}) has n + k components of degree at most 2D + 1 in n + k variables. So `fibre_card` gives a polynomial that is not 0, such that over a point (a, u) where it is not 0 there are at most (2D+2)^(n+k) points (y, L), and so at most this number of points y.

strict_count. (1) Let η > 0 be a lower bound for all |P_e(x)| with x in X. Choose the c_e so small that |c_e·x| ≤ η/2 for all x in X, and such that the product of the polynomials of `independent` (for all S and e_0) is not 0 as a polynomial in u. Then choose a and u with 0 < u_e < (η/2)² such that this product and the polynomials of `few` for the P'_e and all S are not 0 at (a, u). This is possible by `generic_point`.
(2) Let x be in X, let σ_e be the sign of P_e(x) and let δ_e be the positive square root of u_e. Then σ_e P'_e(x) ≥ η - η/2 ≥ δ_e. Take the point y and the set S of `critical` for the P'_e. All numbers P'_e(y) have the sign σ_e, and P'_e(y)² = u_e for e in S. By the choice of c and u the gradients of the P'_e (e in S) at y are linearly independent. So S has at most n elements, and the multiplier m of the distance is not 0. Divide by 2m: with L'_e = L_e/(2m P'_e(y)) we get y_v plus the sum of the L'_e P'_e(y) times the partial derivative v of P'_e at y equal to a_v. So y belongs to the points that `few` counts for S.
(3) The point y has the signs of x, so different x in X have different y. For each S there are at most (2D+2)^(2n) points x with this S, and the number of the sets S with at most n elements is the sum of the binomial coefficients C(m, j) for j ≤ n.

=== STATEMENTS AND FIDELITY
* strict_count : for P_e and X as above, X has at most (2D+2)^(2n) (C(m,0) + ... + C(m,n)) points. Here `V` is the finite type of the variables, n its number of elements, and `ι` the finite type of the indices, m its number of elements. The hypothesis `hs` says: if the products P_e(x) P_e(x') are positive for all e, then x = x'.
* pert P c : the polynomials P_e + c_e·x. independent, few, low : the steps above.
No statement of this file is in the paper. No hypothesis from the literature is used. The theorem of Warren is not used and not claimed: its constant is better.
-/

set_option autoImplicit false

namespace SignPatterns

open MvPolynomial

variable {V ι : Type} [Fintype V] [Fintype ι]

/-- the polynomials with a small linear form added to each of them -/
noncomputable def pert (P : ι → MvPolynomial V ℝ) (c : ι → V → ℝ) (e : ι) : MvPolynomial V ℝ := P e + ∑ v, C (c e v) * X v

omit [Fintype ι] in
theorem eval_pert (P : ι → MvPolynomial V ℝ) (c : ι → V → ℝ) (e : ι) (y : V → ℝ) : eval y (pert P c e) = eval y (P e) + ∑ v, c e v * y v := by
  simp [pert]

omit [Fintype ι] in
theorem eval_pderiv_pert (P : ι → MvPolynomial V ℝ) (c : ι → V → ℝ) (e : ι) (y : V → ℝ) (v : V) :
    eval y (pderiv v (pert P c e)) = eval y (pderiv v (P e)) + c e v := by
  classical
  simp only [pert, map_add, map_sum]
  congr 1
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw; simp [pderiv_X, hw]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype ι] in
theorem degree_pert (P : ι → MvPolynomial V ℝ) (c : ι → V → ℝ) (e : ι) (D : ℕ) (hD : 1 ≤ D) (hP : (P e).totalDegree ≤ D) : (pert P c e).totalDegree ≤ D := by
  refine (totalDegree_add _ _).trans (max_le hP (totalDegree_finsetSum_le fun v _ => ?_))
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X]; omega

omit [Fintype ι] in
/-- For general linear forms and general levels the gradients of the active polynomials are linearly independent: a relation has the coefficient 0 at `e0`. -/
theorem independent (P : ι → MvPolynomial V ℝ) (S : Finset ι) (e0 : ι) (he0 : e0 ∈ S) :
    ∃ G : MvPolynomial ((ι × V) ⊕ ι) ℝ, G ≠ 0 ∧ ∀ (c : ι → V → ℝ) (u : ι → ℝ), eval (Sum.elim (fun p => c p.1 p.2) u) G ≠ 0 →
      ∀ (y : V → ℝ) (L : ι → ℝ), (∀ e ∈ S, eval y (pert P c e) ^ 2 = u e) → (∀ v, ∑ e ∈ S, L e * eval y (pderiv v (pert P c e)) = 0) → L e0 = 0 := by
  classical
  let T : Type := {e // e ∈ S.erase e0}
  let κ : Type := V ⊕ (T ⊕ (T × V))
  let emb : Option T → ι := fun o => o.elim e0 Subtype.val
  have emb_mem : ∀ o, emb o ∈ S := by
    rintro (_ | e)
    · exact he0
    · exact Finset.mem_of_mem_erase e.2
  have emb_inj : Function.Injective emb := by
    rintro (_ | e) (_ | e') h
    · rfl
    · exact absurd h.symm (Finset.ne_of_mem_erase e'.2)
    · exact absurd h (Finset.ne_of_mem_erase e.2)
    · exact congrArg some (Subtype.ext h)
  let cc : Option T → V → MvPolynomial κ ℝ := fun o v => o.elim
    (-(rename Sum.inl (pderiv v (P e0))) - ∑ e : T, X (Sum.inr (Sum.inl e)) * (rename Sum.inl (pderiv v (P e.1)) + X (Sum.inr (Sum.inr (e, v)))))
    fun e => X (Sum.inr (Sum.inr (e, v)))
  let f : (Option T × V) ⊕ Option T → MvPolynomial κ ℝ := Sum.elim (fun p => cc p.1 p.2)
    fun o => (rename Sum.inl (P (emb o)) + ∑ v, cc o v * X (Sum.inl v)) ^ 2
  have card : Fintype.card κ < Fintype.card ((Option T × V) ⊕ Option T) := by
    simp only [κ, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
    ring_nf; omega
  obtain ⟨G, h1, h2⟩ := image_small f card
  let j : (Option T × V) ⊕ Option T → (ι × V) ⊕ ι := Sum.map (Prod.map emb id) emb
  have hj : Function.Injective j := Function.Injective.sumMap (emb_inj.prodMap Function.injective_id) emb_inj
  refine ⟨rename j G, fun h => h1 (rename_injective j hj (h.trans (map_zero _).symm)), fun c u h3 y L h4 h5 => ?_⟩
  by_contra h0
  refine h3 ?_
  rw [eval_rename]
  let x : κ → ℝ := Sum.elim y (Sum.elim (fun e => L e.1 / L e0) fun p => c p.1.1 p.2)
  have hy : x ∘ Sum.inl = y := rfl
  have hc : ∀ o v, eval x (cc o v) = c (emb o) v := by
    rintro (_ | e) v
    · simp only [cc, emb, Option.elim, map_sub, map_neg, map_sum, map_mul, map_add, eval_X, eval_rename, hy]
      have h6 := h5 v
      simp only [eval_pderiv_pert] at h6
      rw [← Finset.add_sum_erase _ _ he0, ← Finset.sum_coe_sort (S.erase e0)] at h6
      have h7 : ∑ e : T, L e.1 / L e0 * (eval y (pderiv v (P e.1)) + c e.1 v) = -(eval y (pderiv v (P e0)) + c e0 v) := by
        have : ∑ e : T, L e.1 / L e0 * (eval y (pderiv v (P e.1)) + c e.1 v) = (∑ e : T, L e.1 * (eval y (pderiv v (P e.1)) + c e.1 v)) / L e0 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun e _ => by ring
        rw [this, div_eq_iff h0]; linarith
      show -(eval y (pderiv v (P e0))) - ∑ e : T, L e.1 / L e0 * (eval y (pderiv v (P e.1)) + c e.1 v) = c e0 v
      rw [h7]; ring
    · simp [cc, emb, x]
  have h6 : (Sum.elim (fun p => c p.1 p.2) u : (ι × V) ⊕ ι → ℝ) ∘ j = fun i => eval x (f i) := by
    funext i
    rcases i with ⟨o, v⟩ | o
    · exact (hc o v).symm
    · simp only [f, j, Function.comp, Sum.map_inr, Sum.elim_inr, map_pow, map_add, map_sum, map_mul, eval_X, eval_rename, hc]
      rw [← h4 _ (emb_mem o), eval_pert]
      rfl
  rw [h6]
  exact h2 x

omit [Fintype ι] in
/-- For general data few points satisfy the rule of Lagrange with a given set `S` of active polynomials. -/
theorem few (Q : ι → MvPolynomial V ℝ) (D : ℕ) (hD : 1 ≤ D) (hQ : ∀ e, (Q e).totalDegree ≤ D) (S : Finset ι) :
    ∃ G : MvPolynomial (V ⊕ ι) ℝ, G ≠ 0 ∧ ∀ (a : V → ℝ) (u : ι → ℝ), eval (Sum.elim a u) G ≠ 0 → ∀ Y : Finset (V → ℝ),
      (∀ y ∈ Y, ∃ L : ι → ℝ, (∀ v, y v + ∑ e ∈ S, L e * (eval y (Q e) * eval y (pderiv v (Q e))) = a v) ∧ ∀ e ∈ S, eval y (Q e) ^ 2 = u e) →
      Y.card ≤ (2 * D + 2) ^ (Fintype.card V + S.card) := by
  classical
  let Φ : V ⊕ S → MvPolynomial (V ⊕ S) ℝ := Sum.elim
    (fun v => X (Sum.inl v) + ∑ e : S, X (Sum.inr e) * (rename Sum.inl (Q e.1) * rename Sum.inl (pderiv v (Q e.1)))) fun e => rename Sum.inl (Q e.1) ^ 2
  have hΦ : ∀ i, (Φ i).totalDegree ≤ 2 * D + 1 := by
    rintro (v | e)
    · refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_finsetSum_le fun e _ => ?_))
      · rw [totalDegree_X]; omega
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]
        have h1 := (totalDegree_rename_le (Sum.inl : V → V ⊕ S) (Q e.1)).trans (hQ e.1)
        have h2 := (totalDegree_rename_le (Sum.inl : V → V ⊕ S) (pderiv v (Q e.1))).trans ((degree_pderiv_le _ v).trans (hQ e.1))
        have h3 := totalDegree_mul (rename (Sum.inl : V → V ⊕ S) (Q e.1)) (rename Sum.inl (pderiv v (Q e.1)))
        omega
    · refine (totalDegree_pow _ _).trans ?_
      have h1 := (totalDegree_rename_le (Sum.inl : V → V ⊕ S) (Q e.1)).trans (hQ e.1)
      omega
  obtain ⟨G, h1, h2⟩ := fibre_card Φ (2 * D + 1) hΦ
  let j : V ⊕ S → V ⊕ ι := Sum.map id Subtype.val
  have hj : Function.Injective j := Function.Injective.sumMap Function.injective_id Subtype.val_injective
  refine ⟨rename j G, fun h => h1 (rename_injective j hj (h.trans (map_zero _).symm)), fun a u h3 Y hY => ?_⟩
  rw [eval_rename] at h3
  choose! L hL1 hL2 using hY
  let g : (V → ℝ) → V ⊕ S → ℝ := fun y => Sum.elim y fun e => L y e.1
  have hg : Function.Injective g := fun y z h => funext fun v => congrFun h (Sum.inl v)
  have h4 := h2 _ h3 (Y.image g) ?_
  · rw [Finset.card_image_of_injective _ hg, Fintype.card_sum, Fintype.card_coe] at h4
    exact h4
  · intro x hx i
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have hyy : g y ∘ Sum.inl = y := rfl
    rcases i with v | e
    · simp only [Φ, Sum.elim_inl, map_add, map_sum, map_mul, eval_X, eval_rename, hyy]
      show y v + ∑ e : S, L y e.1 * (eval y (Q e.1) * eval y (pderiv v (Q e.1))) = a v
      rw [← hL1 y hy v, ← Finset.sum_coe_sort S]
    · simp only [Φ, Sum.elim_inr, map_pow, eval_rename, hyy]
      exact hL2 y hy e.1 e.2

/-- finitely many positive numbers have a positive lower bound -/
theorem low {α : Type} (F : Finset α) (f : α → ℝ) (h : ∀ a ∈ F, 0 < f a) : ∃ η : ℝ, 0 < η ∧ ∀ a ∈ F, η ≤ f a := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a F _ ih =>
    obtain ⟨η, h1, h2⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨min η (f a), lt_min h1 (h a (Finset.mem_insert_self _ _)), fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h2 b hb)

/-- **The number of the strict sign patterns.** Let `P e` be finitely many real polynomials of degree at most `D` in the variables `V`, and let `X` be a finite set of
points at which no `P e` is 0, such that two different points of `X` have different signs at some `P e`. Then `X` has at most
`(2D + 2)^(2n) * (C(m,0) + ... + C(m,n))` points, where `n` is the number of the variables and `m` the number of the polynomials. -/
theorem strict_count (P : ι → MvPolynomial V ℝ) (D : ℕ) (hD : 1 ≤ D) (hP : ∀ e, (P e).totalDegree ≤ D) (X : Finset (V → ℝ))
    (h0 : ∀ x ∈ X, ∀ e, eval x (P e) ≠ 0) (hs : ∀ x ∈ X, ∀ x' ∈ X, (∀ e, 0 < eval x (P e) * eval x' (P e)) → x = x') :
    X.card ≤ (2 * D + 2) ^ (2 * Fintype.card V) * ∑ j ∈ Finset.range (Fintype.card V + 1), (Fintype.card ι).choose j := by
  classical
  set n := Fintype.card V with hn
  obtain ⟨η, η0, hη⟩ := low (X ×ˢ (Finset.univ : Finset ι)) (fun p => |eval p.1 (P p.2)|) fun p hp => abs_pos.2 (h0 _ (Finset.mem_product.1 hp).1 _)
  have hη' : ∀ x ∈ X, ∀ e, η ≤ |eval x (P e)| := fun x hx e => hη (x, e) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
  let M : ℝ := 1 + ∑ x ∈ X, ∑ v, |x v|
  have M0 : 0 < M := by positivity
  have hM : ∀ x ∈ X, ∀ v, |x v| ≤ M := by
    intro x hx v
    have h1 : |x v| ≤ ∑ v, |x v| := Finset.single_le_sum (f := fun v => |x v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
    have h2 : ∑ v, |x v| ≤ ∑ x ∈ X, ∑ v, |x v| := Finset.single_le_sum (f := fun x : V → ℝ => ∑ v, |x v|) (fun _ _ => by positivity) hx
    simp only [M]; linarith
  let ρ : ℝ := η / (2 * M * (n + 1))
  have ρ0 : 0 < ρ := by positivity
  -- the linear forms
  have hG1 : ∀ p : Finset ι × ι, ∃ G : MvPolynomial ((ι × V) ⊕ ι) ℝ, G ≠ 0 ∧ (p.2 ∈ p.1 → ∀ (c : ι → V → ℝ) (u : ι → ℝ),
      eval (Sum.elim (fun p => c p.1 p.2) u) G ≠ 0 → ∀ (y : V → ℝ) (L : ι → ℝ), (∀ e ∈ p.1, eval y (pert P c e) ^ 2 = u e) →
        (∀ v, ∑ e ∈ p.1, L e * eval y (pderiv v (pert P c e)) = 0) → L p.2 = 0) := by
    intro p
    by_cases hp : p.2 ∈ p.1
    · obtain ⟨G, h1, h2⟩ := independent P p.1 p.2 hp
      exact ⟨G, h1, fun _ => h2⟩
    · exact ⟨1, one_ne_zero, fun h => absurd h hp⟩
  choose G1 hG1a hG1b using hG1
  obtain ⟨w, hw1, hw2⟩ := generic_point (∏ p, G1 p) (Finset.prod_ne_zero_iff.2 fun p _ => hG1a p) (Sum.elim (fun _ => -ρ) fun _ => 0) (Sum.elim (fun _ => ρ) fun _ => 1) (by
    rintro (_ | _)
    · simpa using ρ0
    · simp)
  let c : ι → V → ℝ := fun e v => w (Sum.inl (e, v))
  have hc : ∀ e v, |c e v| ≤ ρ := fun e v => by
    have := hw1 (Sum.inl (e, v))
    exact abs_le.2 ⟨this.1.le, this.2.le⟩
  have near : ∀ x ∈ X, ∀ e, |∑ v, c e v * x v| ≤ η / 2 := by
    intro x hx e
    calc |∑ v, c e v * x v| ≤ ∑ v, |c e v * x v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : V, ρ * M := Finset.sum_le_sum fun v _ => by
          rw [abs_mul]; exact mul_le_mul (hc e v) (hM x hx v) (abs_nonneg _) ρ0.le
      _ = n * (ρ * M) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = η / 2 * (n / (n + 1)) := by simp only [ρ]; field_simp
      _ ≤ η / 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]; linarith
      _ = η / 2 := mul_one _
  -- the centre and the levels
  let H1 : MvPolynomial (V ⊕ ι) ℝ := bind₁ (Sum.elim (fun p => C (c p.1 p.2)) fun e => MvPolynomial.X (Sum.inr e)) (∏ p, G1 p)
  have hH1 : ∀ a u, eval (Sum.elim a u) H1 = eval (Sum.elim (fun p => c p.1 p.2) u) (∏ p, G1 p) := by
    intro a u
    simp only [H1]
    rw [← aeval_eq_eval, aeval_bind₁, ← aeval_eq_eval]
    congr 2
    funext i
    rcases i with p | e <;> simp
  have H1ne : H1 ≠ 0 := by
    intro h
    have h1 := hH1 (fun _ => 0) fun e => w (Sum.inr e)
    rw [h, map_zero] at h1
    refine hw2 (Eq.trans ?_ h1.symm)
    congr 2
    funext i
    rcases i with p | e <;> rfl
  choose G2 hG2a hG2b using few (pert P c) D hD fun e => degree_pert P c e D hD (hP e)
  obtain ⟨z, hz1, hz2⟩ := generic_point (H1 * ∏ S, G2 S) (mul_ne_zero H1ne (Finset.prod_ne_zero_iff.2 fun S _ => hG2a S)) (Sum.elim (fun _ => 0) fun _ => 0)
    (Sum.elim (fun _ => 1) fun _ => (η / 2) ^ 2) (by
    rintro (_ | _)
    · simp
    · simp only [Sum.elim_inr]; positivity)
  let a : V → ℝ := fun v => z (Sum.inl v)
  let u : ι → ℝ := fun e => z (Sum.inr e)
  have hz : z = Sum.elim a u := by funext i; rcases i with v | e <;> rfl
  rw [hz, map_mul, hH1, map_prod, map_prod] at hz2
  have gen1 : ∀ p, eval (Sum.elim (fun p => c p.1 p.2) u) (G1 p) ≠ 0 := fun p => Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hz2) p (Finset.mem_univ _)
  have gen2 : ∀ S, eval (Sum.elim a u) (G2 S) ≠ 0 := fun S => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hz2) S (Finset.mem_univ _)
  have u0 : ∀ e, 0 < u e := fun e => (hz1 (Sum.inr e)).1
  have u1 : ∀ e, u e < (η / 2) ^ 2 := fun e => (hz1 (Sum.inr e)).2
  have d0 : ∀ e, 0 < Real.sqrt (u e) := fun e => Real.sqrt_pos.2 (u0 e)
  have d1 : ∀ e, Real.sqrt (u e) ≤ η / 2 := fun e => Real.sqrt_le_iff.2 ⟨by positivity, (u1 e).le⟩
  -- the nearest points
  have key : ∀ x ∈ X, ∃ (y : V → ℝ) (S : Finset ι), (∀ e, 0 < eval x (P e) * eval y (pert P c e)) ∧ S.card ≤ n ∧
      ∃ L : ι → ℝ, (∀ v, y v + ∑ e ∈ S, L e * (eval y (pert P c e) * eval y (pderiv v (pert P c e))) = a v) ∧ ∀ e ∈ S, eval y (pert P c e) ^ 2 = u e := by
    intro x hx
    let σ : ι → ℝ := fun e => if 0 < eval x (P e) then 1 else -1
    have hσ : ∀ e, σ e * σ e = 1 := fun e => by simp only [σ]; split_ifs <;> norm_num
    have hσ' : ∀ e, σ e * eval x (P e) = |eval x (P e)| := fun e => by
      simp only [σ]
      split_ifs with h
      · rw [one_mul, abs_of_pos h]
      · rw [neg_one_mul, abs_of_nonpos (not_lt.1 h)]
    have hσ'' : ∀ e (t : ℝ), |σ e * t| = |t| := fun e t => by simp only [σ]; split_ifs <;> simp
    have start : ∀ e, Real.sqrt (u e) ≤ σ e * eval x (pert P c e) := by
      intro e
      rw [eval_pert, mul_add, hσ']
      have h1 := hη' x hx e
      have h2 := near x hx e
      rw [← hσ'' e] at h2
      have h3 := (abs_le.1 h2).1
      have h4 := d1 e
      linarith
    obtain ⟨y, S, L, m, h1, h2, h3, h4⟩ := critical (pert P c) a σ (fun e => Real.sqrt (u e)) x start
    have sq : ∀ e ∈ S, eval y (pert P c e) ^ 2 = u e := by
      intro e he
      have h5 := congrArg (fun t => t ^ 2) (h2 e he)
      simp only [mul_pow, Real.sq_sqrt (u0 e).le] at h5
      rw [sq, hσ, one_mul] at h5
      exact h5
    have ne : ∀ e, eval y (pert P c e) ≠ 0 := by
      intro e h5
      have := h1 e
      rw [h5, mul_zero] at this
      exact absurd (d0 e) (not_lt.2 this)
    have ind : ∀ L : ι → ℝ, (∀ v, ∑ e ∈ S, L e * eval y (pderiv v (pert P c e)) = 0) → ∀ e ∈ S, L e = 0 := fun L hL e he =>
      hG1b (S, e) he c u (gen1 _) y L sq hL
    have m0 : m ≠ 0 := by
      intro hm
      rcases h4 with h4 | ⟨e, he, h4⟩
      · exact h4 hm
      · refine h4 (ind L (fun v => ?_) e he)
        have := h3 v
        rwa [hm, zero_mul, add_zero] at this
    refine ⟨y, S, fun e => ?_, ?_, fun e => L e / (2 * m * eval y (pert P c e)), fun v => ?_, sq⟩
    · have h5 : 0 < (σ e * eval x (P e)) * (σ e * eval y (pert P c e)) := by
        refine mul_pos ?_ ((d0 e).trans_le (h1 e))
        rw [hσ']; exact abs_pos.2 (h0 x hx e)
      have h6 : (σ e * eval x (P e)) * (σ e * eval y (pert P c e)) = (σ e * σ e) * (eval x (P e) * eval y (pert P c e)) := by ring
      rwa [h6, hσ, one_mul] at h5
    · have h5 : LinearIndependent ℝ fun e : S => fun v => eval y (pderiv v (pert P c e.1)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg e
        have h6 := ind (fun e => if h : e ∈ S then g ⟨e, h⟩ else 0) (fun v => ?_) e.1 e.2
        · simpa using h6
        · have h7 := congrFun hg v
          rw [← Finset.sum_coe_sort S]
          simpa using h7
      have h6 := h5.fintype_card_le_finrank
      rwa [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] at h6
    · have h5 := h3 v
      have h6 : ∑ e ∈ S, L e / (2 * m * eval y (pert P c e)) * (eval y (pert P c e) * eval y (pderiv v (pert P c e))) =
          (∑ e ∈ S, L e * eval y (pderiv v (pert P c e))) / (2 * m) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun e _ => ?_
        have := ne e
        field_simp
      rw [h6]
      have h7 : ∑ e ∈ S, L e * eval y (pderiv v (pert P c e)) = -(m * (2 * (y v - a v))) := by linarith
      rw [h7]
      field_simp
      ring
  choose! y S hy1 hy2 hy3 using key
  -- the count
  have maps : ∀ x ∈ X, S x ∈ (Finset.univ : Finset (Finset ι)).filter fun S => S.card ≤ n := fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, hy2 x hx⟩
  have fib : ∀ T ∈ (Finset.univ : Finset (Finset ι)).filter fun S => S.card ≤ n, (X.filter fun x => S x = T).card ≤ (2 * D + 2) ^ (2 * n) := by
    intro T hT
    have hT' : T.card ≤ n := (Finset.mem_filter.1 hT).2
    have inj : Set.InjOn y (X.filter fun x => S x = T) := by
      intro x hx x' hx' h
      have h1 := (Finset.mem_filter.1 hx).1
      have h2 := (Finset.mem_filter.1 hx').1
      refine hs x h1 x' h2 fun e => ?_
      have h3 := hy1 x h1 e
      have h4 := hy1 x' h2 e
      rw [← h] at h4
      have h5 := mul_pos h3 h4
      have h6 : eval x (P e) * eval (y x) (pert P c e) * (eval x' (P e) * eval (y x) (pert P c e)) = eval x (P e) * eval x' (P e) * eval (y x) (pert P c e) ^ 2 := by ring
      rw [h6] at h5
      exact pos_of_mul_pos_left h5 (sq_nonneg _)
    rw [← Finset.card_image_of_injOn inj]
    refine (hG2b T a u (gen2 T) _ fun y' hy' => ?_).trans (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy'
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    have := hy3 x h1
    rwa [h2] at this
  have sets : ((Finset.univ : Finset (Finset ι)).filter fun S => S.card ≤ n).card ≤ ∑ j ∈ Finset.range (n + 1), (Fintype.card ι).choose j := by
    have h1 : ((Finset.univ : Finset (Finset ι)).filter fun S => S.card ≤ n) ⊆ (Finset.range (n + 1)).biUnion fun j => Finset.powersetCard j Finset.univ := by
      intro T hT
      exact Finset.mem_biUnion.2 ⟨T.card, Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hT).2), Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩
    refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.card_powersetCard, Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise maps]
  refine (Finset.sum_le_card_nsmul _ _ _ fib).trans ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ sets

end SignPatterns
