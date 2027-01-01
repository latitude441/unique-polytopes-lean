/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Hand proof and fidelity statement

How many points lie over a general value of a polynomial map with as many components as variables. This is a weak form of the bound of Bézout, with an elementary proof. It is a step of the proof of the theorem of Alon in `Library/SignPatterns/AlonBound.lean`.

=== HAND PROOF
monos_mul. Write m(t) for the number of the monomials of degree at most t in M variables. Divide each exponent by q > 0 with remainder. The quotients are the exponents of a monomial of degree at most t if the first monomial has degree at most tq, and there are q^M possible lists of remainders. So m(tq) ≤ q^M m(t).

finrank_le. The monomials of degree at most t are a basis of the space of the polynomials of degree at most t.

image_small. More polynomials than variables are algebraically dependent, because the transcendence degree of the polynomial ring is the number of the variables. The relation is a polynomial that is not 0 and that is 0 at all values.

generic_point. A real polynomial that is 0 on a product of infinite sets is 0.

fibre_values. Let Φ have M components of degree at most D in M variables, let l have degree at most 1, and put B = (D+1)^M. The products l^a Φ^b with a ≤ B and |b| ≤ B have degree at most B + BD = B(D+1). There are (B+1) m(B) of them, and the space of the polynomials of degree at most B(D+1) has the dimension m(B(D+1)) ≤ B m(B). So there is a linear relation between them, that is, the sum over a of G_a(Φ) l^a is 0, where some G_a, say G, is not 0. Let G(z) ≠ 0. At each point x with Φ(x) = z the number l(x) is a zero of the polynomial with the coefficients G_a(z) in one variable T. This polynomial is not 0 and has degree at most B. So l takes at most B values on the fibre.

separate. Two different points x, y have different values of the sum of s^i x_i for all s that are not zeros of the polynomial with the coefficients x_i - y_i in s. This polynomial is not 0 and has fewer than M zeros or M = 0. For at most c points there are at most c² pairs, so one of the numbers s = 0, ..., c²M is not a zero for any pair.

fibre_card. Take the product of the polynomials G of `fibre_values` for the linear forms of `separate` with c = B + 1. Suppose that a fibre over a point z where this product is not 0 has B + 1 points. One of the linear forms separates them, so it has B + 1 values on the fibre. This contradicts `fibre_values`.

=== STATEMENTS AND FIDELITY
* fibre_card : let Φ be given by M polynomials of degree at most D in M variables, with real coefficients. There is a polynomial G that is not 0 such that for each z with G(z) ≠ 0 each finite set of points x with Φ(x) = z has at most (D+1)^M points.
* fibre_values : the same bound for the number of the values of one form l of degree at most 1 on such a set.
* separate, generic_point, image_small, monos_mul, finrank_le : the steps above.
The variables are the elements of a finite type κ, and M is its number of elements. No statement of this file is in the paper. No hypothesis from the literature is used.
-/

set_option autoImplicit false

namespace SignPatterns

open MvPolynomial

variable {κ τ : Type} [Fintype κ] [Fintype τ]

/-- the number of the monomials of degree at most `t` in the variables `κ` -/
noncomputable def monos (κ : Type) [Fintype κ] (t : ℕ) : ℕ := Nat.card {b : κ → ℕ // ∑ i, b i ≤ t}

instance finite_exps (t : ℕ) : Finite {b : κ → ℕ // ∑ i, b i ≤ t} := by
  refine Finite.of_injective (β := κ → Fin (t + 1))
    (fun b i => ⟨b.1 i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans b.2)⟩) fun b c h => ?_
  exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

theorem monos_pos (t : ℕ) : 0 < monos κ t := by
  have : Nonempty {b : κ → ℕ // ∑ i, b i ≤ t} := ⟨⟨fun _ => 0, by simp⟩⟩
  exact Nat.card_pos

/-- division with remainder of the exponents -/
theorem monos_mul (t q : ℕ) (hq : 0 < q) : monos κ (t * q) ≤ q ^ Fintype.card κ * monos κ t := by
  classical
  have h : Nat.card ((κ → Fin q) × {b : κ → ℕ // ∑ i, b i ≤ t}) = q ^ Fintype.card κ * monos κ t := by
    rw [Nat.card_prod, monos, Nat.card_eq_fintype_card (α := κ → Fin q), Fintype.card_fun, Fintype.card_fin]
  rw [← h, monos]
  refine Nat.card_le_card_of_injective (fun b => (fun i => ⟨b.1 i % q, Nat.mod_lt _ hq⟩, ⟨fun i => b.1 i / q, ?_⟩)) fun b c e => ?_
  · have h1 : (∑ i, b.1 i / q) * q ≤ t * q := by
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _).trans b.2
    exact Nat.le_of_mul_le_mul_right h1 hq
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    refine Subtype.ext (funext fun i => ?_)
    have h1 : b.1 i % q = c.1 i % q := congrArg Fin.val (congrFun e1 i)
    have h2 : b.1 i / q = c.1 i / q := congrFun (congrArg Subtype.val e2) i
    rw [← Nat.div_add_mod (b.1 i) q, ← Nat.div_add_mod (c.1 i) q, h1, h2]

theorem finrank_le (t : ℕ) : Module.finrank ℝ (restrictTotalDegree κ ℝ t) = monos κ t := by
  refine (Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ {n : κ →₀ ℕ | (n.sum fun _ e => e) ≤ t})).trans ?_
  refine Nat.card_congr (Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun n => ?_)
  show (n.sum fun _ e => e) ≤ t ↔ _
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  rfl

/-- more polynomials than variables: the values lie in a hypersurface -/
theorem image_small (f : τ → MvPolynomial κ ℝ) (h : Fintype.card κ < Fintype.card τ) :
    ∃ G : MvPolynomial τ ℝ, G ≠ 0 ∧ ∀ x : κ → ℝ, eval (fun i => eval x (f i)) G = 0 := by
  have h1 : ¬ AlgebraicIndependent ℝ f := fun h2 => by
    have := h2.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain] at this
    simp only [Cardinal.mk_fintype, Cardinal.lift_natCast, Nat.cast_le] at this
    omega
  rw [algebraicIndependent_iff] at h1
  push Not at h1
  obtain ⟨G, h2, h3⟩ := h1
  refine ⟨G, h3, fun x => ?_⟩
  have h4 := congrArg (eval x) h2
  rw [map_zero, aeval_def, eval₂_eq', map_sum] at h4
  rw [eval_eq', ← h4]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, map_prod]
  simp [algebraMap_eq]

omit [Fintype τ] in
/-- a polynomial that is not zero has a point in each open box where its value is not 0 -/
theorem generic_point (p : MvPolynomial τ ℝ) (hp : p ≠ 0) (lo hi : τ → ℝ) (h : ∀ i, lo i < hi i) :
    ∃ x : τ → ℝ, (∀ i, x i ∈ Set.Ioo (lo i) (hi i)) ∧ eval x p ≠ 0 := by
  by_contra hc
  push Not at hc
  refine hp (funext_set (fun i => Set.Ioo (lo i) (hi i)) (fun i => Set.Ioo_infinite (h i)) fun x hx => ?_)
  rw [map_zero]
  exact hc x fun i => hx i trivial

/-- one linear form takes few values on a fibre -/
theorem fibre_values (Φ : κ → MvPolynomial κ ℝ) (D : ℕ) (hΦ : ∀ i, (Φ i).totalDegree ≤ D) (l : MvPolynomial κ ℝ) (hl : l.totalDegree ≤ 1) :
    ∃ G : MvPolynomial κ ℝ, G ≠ 0 ∧ ∀ z : κ → ℝ, eval z G ≠ 0 → ∀ X : Finset (κ → ℝ), (∀ x ∈ X, ∀ i, eval x (Φ i) = z i) →
      (X.image fun x => eval x l).card ≤ (D + 1) ^ Fintype.card κ := by
  classical
  set B : ℕ := (D + 1) ^ Fintype.card κ with hB
  have : Fintype {b : κ → ℕ // ∑ i, b i ≤ B} := Fintype.ofFinite _
  have deg : ∀ (a : Fin (B + 1)) (b : {b : κ → ℕ // ∑ i, b i ≤ B}), l ^ a.1 * ∏ i, Φ i ^ b.1 i ∈ restrictTotalDegree κ ℝ (B * (D + 1)) := by
    intro a b
    rw [mem_restrictTotalDegree]
    have h1 : (l ^ a.1).totalDegree ≤ B := by
      refine (totalDegree_pow _ _).trans ?_
      calc a.1 * l.totalDegree ≤ B * 1 := Nat.mul_le_mul (Nat.lt_succ_iff.1 a.2) hl
        _ = B := mul_one _
    have h2 : (∏ i, Φ i ^ b.1 i).totalDegree ≤ B * D := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ i, (Φ i ^ b.1 i).totalDegree ≤ ∑ i, b.1 i * D := Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hΦ i))
        _ = (∑ i, b.1 i) * D := by rw [Finset.sum_mul]
        _ ≤ B * D := Nat.mul_le_mul_right _ b.2
    refine (totalDegree_mul _ _).trans ((Nat.add_le_add h1 h2).trans (le_of_eq ?_))
    ring
  let v : Fin (B + 1) × {b : κ → ℕ // ∑ i, b i ≤ B} → restrictTotalDegree κ ℝ (B * (D + 1)) := fun p => ⟨_, deg p.1 p.2⟩
  have dep : ¬ LinearIndependent ℝ v := fun hv => by
    have h1 := hv.fintype_card_le_finrank
    rw [finrank_le, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card (α := {b : κ → ℕ // ∑ i, b i ≤ B})] at h1
    have h2 := monos_mul (κ := κ) B (D + 1) (Nat.succ_pos _)
    have h3 : 0 < monos κ B := monos_pos B
    have h4 : (B + 1) * monos κ B ≤ B * monos κ B := h1.trans h2
    nlinarith
  obtain ⟨g, h1, ⟨a0, b0⟩, h2⟩ := Fintype.not_linearIndependent_iff.1 dep
  let co : Fin (B + 1) → (κ → ℝ) → ℝ := fun a z => ∑ b : {b : κ → ℕ // ∑ i, b i ≤ B}, g (a, b) * ∏ i, z i ^ b.1 i
  let G : MvPolynomial κ ℝ := ∑ b : {b : κ → ℕ // ∑ i, b i ≤ B}, monomial (Finsupp.equivFunOnFinite.symm b.1) (g (a0, b))
  have hG : ∀ z, eval z G = co a0 z := by
    intro z
    simp only [G, co, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    rfl
  refine ⟨G, fun h0 => h2 ?_, fun z hz X hX => ?_⟩
  · have := congrArg (fun q : MvPolynomial κ ℝ => q.coeff (Finsupp.equivFunOnFinite.symm b0.1)) h0
    simp only [G, coeff_sum, coeff_monomial, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    rw [Finset.sum_eq_single b0] at this
    · simpa using this
    · intro b _ hb
      rw [ite_eq_right]
      intro e
      exact hb (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective e))
    · intro h; exact absurd (Finset.mem_univ _) h
  · let p : Polynomial ℝ := ∑ a : Fin (B + 1), Polynomial.C (co a z) * Polynomial.X ^ a.1
    have hp : p ≠ 0 := by
      intro h0
      have := congrArg (fun q => Polynomial.coeff q a0.1) h0
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single a0] at this
      · rw [ite_eq_left rfl, mul_one] at this
        exact hz ((hG z).trans this)
      · intro a _ ha
        rw [ite_eq_right fun e => ha (Fin.ext e.symm), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hd : p.natDegree ≤ B := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 a.2)
    have hr : (X.image fun x => eval x l) ⊆ p.roots.toFinset := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
      have h3 := congrArg (fun q : restrictTotalDegree κ ℝ (B * (D + 1)) => eval x q.1) h1
      simp only [v, Submodule.coe_sum, Submodule.coe_smul, map_sum, smul_eval, map_mul, map_pow, map_prod, ZeroMemClass.coe_zero, map_zero] at h3
      rw [Fintype.sum_prod_type] at h3
      rw [← h3]
      simp only [p, co, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [hX x hx]
      ring
    exact (Finset.card_le_card hr).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hd))

/-- one of finitely many linear forms separates the points of a finite set -/
theorem separate (c : ℕ) (X : Finset (κ → ℝ)) (hX : X.card ≤ c) (e : κ ≃ Fin (Fintype.card κ)) :
    ∃ s ∈ Finset.range (c * c * Fintype.card κ + 1), Set.InjOn (fun x : κ → ℝ => ∑ i, (s : ℝ) ^ (e i).1 * x i) X := by
  classical
  let q : (κ → ℝ) × (κ → ℝ) → Polynomial ℝ := fun p => ∑ i, Polynomial.C (p.1 i - p.2 i) * Polynomial.X ^ (e i).1
  have hq : ∀ p, p.1 ≠ p.2 → q p ≠ 0 := by
    intro p hp h0
    refine hp (funext fun j => ?_)
    have := congrArg (fun r => Polynomial.coeff r (e j).1) h0
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single j] at this
    · rw [ite_eq_left rfl, mul_one] at this; linarith
    · intro i _ hi
      rw [ite_eq_right fun h => hi (e.injective (Fin.ext h.symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd : ∀ p, (q p).natDegree ≤ Fintype.card κ := fun p =>
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (e i).2.le
  let bad : Finset ℝ := X.offDiag.biUnion fun p => (q p).roots.toFinset
  have hbad : bad.card ≤ c * c * Fintype.card κ := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Fintype.card κ) fun p _ =>
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hd p))).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    rw [Finset.offDiag_card]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hX hX)
  obtain ⟨s, h1, h2⟩ : ∃ s ∈ Finset.range (c * c * Fintype.card κ + 1), (s : ℝ) ∉ bad := by
    by_contra hc
    push Not at hc
    have := Finset.card_le_card_of_injOn (s := Finset.range (c * c * Fintype.card κ + 1)) (t := bad) (fun s => (s : ℝ)) hc fun a _ b _ h => Nat.cast_injective h
    rw [Finset.card_range] at this
    omega
  refine ⟨s, h1, fun x hx y hy hxy => ?_⟩
  by_contra hne
  refine h2 (Finset.mem_biUnion.2 ⟨(x, y), Finset.mem_offDiag.2 ⟨hx, hy, hne⟩, ?_⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hq _ hne), Polynomial.IsRoot.def]
  simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have h3 : ∑ i, (s : ℝ) ^ (e i).1 * x i = ∑ i, (s : ℝ) ^ (e i).1 * y i := hxy
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h3
  rw [← h3]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The fibres of a polynomial map.** Let `Φ` be given by as many polynomials of degree at most `D` as there are variables. For each `z` outside a hypersurface the
fibre over `z` has at most `(D + 1) ^ M` points, where `M` is the number of the variables. -/
theorem fibre_card (Φ : κ → MvPolynomial κ ℝ) (D : ℕ) (hΦ : ∀ i, (Φ i).totalDegree ≤ D) :
    ∃ G : MvPolynomial κ ℝ, G ≠ 0 ∧ ∀ z : κ → ℝ, eval z G ≠ 0 → ∀ X : Finset (κ → ℝ), (∀ x ∈ X, ∀ i, eval x (Φ i) = z i) →
      X.card ≤ (D + 1) ^ Fintype.card κ := by
  classical
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  set B : ℕ := (D + 1) ^ Fintype.card κ with hB
  let l : ℕ → MvPolynomial κ ℝ := fun s => ∑ i, C ((s : ℝ) ^ (e i).1) * X i
  have hl : ∀ s, (l s).totalDegree ≤ 1 := by
    intro s
    refine totalDegree_finsetSum_le fun i _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
  have hev : ∀ s x, eval x (l s) = ∑ i, (s : ℝ) ^ (e i).1 * x i := by
    intro s x; simp [l, map_sum]
  choose G hG1 hG2 using fun s => fibre_values Φ D hΦ (l s) (hl s)
  refine ⟨∏ s ∈ Finset.range ((B + 1) * (B + 1) * Fintype.card κ + 1), G s, Finset.prod_ne_zero_iff.2 fun s _ => hG1 s, fun z hz X hX => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨Y, hY1, hY2⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
  obtain ⟨s, h1, h2⟩ := separate (B + 1) Y hY2.le e
  rw [map_prod] at hz
  have h3 := hG2 s z (Finset.prod_ne_zero_iff.1 hz s h1) Y fun x hx => hX x (hY1 hx)
  simp only [hev] at h3
  rw [Finset.card_image_of_injOn h2] at h3
  omega

end SignPatterns
