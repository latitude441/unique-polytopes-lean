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
Written from the Lean proof. The file gives the counting step for Theorem 1.5(b) of the paper Projectively unique polytopes in every dimension at least four: their number and their fields of realization.

Objects. K is a field, and polynomials are in finitely many variables indexed by a set X. For a point p in K^X let m_p be the ideal of the polynomials that are 0 at p. The height of an ideal is the usual one (the least height of a prime that contains it).

le_height_point. The height of m_p is at least |X|. Number the variables 0, ..., N-1. Let phi_j be the endomorphism of the polynomial ring that replaces the variable number i by the constant p_i for i < j and keeps the other variables. Its kernel P_j is prime, since the ring is a domain. phi_(j+1) after phi_j is phi_(j+1), so P_j is contained in P_(j+1). The polynomial x_j - p_j (for the variable number j) is in P_(j+1) and not in P_j, since x_j - p_j is not the zero polynomial. So P_0 < P_1 < ... < P_N is a strict chain of primes, and the height of P_N is at least N. The evaluation at p factors through phi_N, so P_N is contained in m_p, and the height of m_p is at least N.

card_le_of_isolated. Let K be algebraically closed, let p be a common zero of polynomials f_1, ..., f_E in N variables, and let h be a polynomial with h(p) not 0 such that p is the only common zero z with h(z) not 0. Then N <= E. Let I be the ideal of the f_k. Then m_p is a minimal prime over I: let q be a prime with I in q and q in m_p, and let g be in m_p. The polynomial g*h is 0 at each zero z of q, since z is a common zero of the f_k, and either h(z) = 0 or z = p. By the Nullstellensatz g*h is in q. The polynomial h is not in m_p, so it is not in q, and g is in q. So q = m_p. By Krull's height theorem the height of a minimal prime over an ideal with E generators is at most E. With le_height_point, N <= E.

eval_val. The polynomial val(F,i) = sum over k of X_(F,k)*X_(i,k) has at the point given by the coordinates of all points x_i and all forms a_F the value a_F.x_i (the standard bilinear product, without complex conjugation).

count. Let points x_i in C^r (i in a finite set P) and forms a_F in C^r (F in a finite set Q) be given. Join i and F by an edge if a_F.x_i is not 0. Suppose that the points span C^r and that this graph on P and Q is connected. Put s = |P| + |Q|. The coordinates of all points and forms are r*s variables. Choose a basis x_(b_1), ..., x_(b_r) among the points and a spanning tree T of the graph; T has s - 1 edges. Consider these equations for (x', a'):
 (1) a'_F.x'_i = 0 for each pair with a_F.x_i = 0 (I pairs);
 (2) x'_(b_j) = x_(b_j) for j = 1, ..., r (r^2 equations);
 (3) a'_F.x'_i = a_F.x_i for each edge of T (s - 1 equations).
The point (x,a) solves them. Let (x',a') be a solution with h(x',a') not 0. By (1) and the hypothesis, (x',a') is equivalent to (x,a): x'_i = c_i*g(x_i) with a linear isomorphism g and c_i not 0, and a'_F.g(y) = d_F*(a_F.y) with d_F not 0. By (3), c_i*d_F = 1 for each edge of T, as a_F.x_i is not 0 there. So the function with the values c_i and 1/d_F is constant along T. As T is connected, there is one number c with c_i = c and d_F = 1/c for all i and F. By (2), g(x_(b_j)) = c^-1*x_(b_j), so g is the multiplication by c^-1. Hence x' = x and a' = a. So (x,a) is isolated in the sense of card_le_of_isolated, and the number of variables is at most the number of equations: r*s <= I + r^2 + (s - 1).

=== STATEMENTS
* le_height_point : Let K be a field, X a finite set and p in K^X. Then |X| is at most the height of the ideal of all polynomials over K in the variables of X that are 0 at p.
  Reader verdict: FAITHFUL
* eval_val : Let x_i in C^r for i in P and a_F in C^r for F in Q. For all F in Q and i in P, the polynomial sum over k of X_(F,k)*X_(i,k) in the coordinate variables of all points and all forms has at the point given by (x,a) the value a_F.x_i, the sum over k of (a_F)_k*(x_i)_k.
  Reader verdict: FAITHFUL
* count : Let P and Q be finite sets, r a natural number, x_i in C^r for i in P and a_F in C^r for F in Q. Suppose that the x_i span C^r, and that the graph with the vertex set P + Q (disjoint union), in which i and F are joined exactly if a_F.x_i is not 0, is connected (so it is not empty). Let h be a complex polynomial in the coordinates of all points and forms with h(x,a) not 0. Suppose that for all x', a' with (a'_F.x'_i = 0 whenever a_F.x_i = 0) and h(x',a') not 0, there are a linear automorphism g of C^r, numbers c_i not 0 with x'_i = c_i*g(x_i) for all i, and numbers d_F not 0 with a'_F.g(y) = d_F*(a_F.y) for all F and all y. Then r*(|P| + |Q|) + 1 <= I + r^2 + (|P| + |Q|), where I is the number of the pairs (F,i) with a_F.x_i = 0. The products are bilinear, without complex conjugation.
  Reader verdict: FAITHFUL
-/

open MvPolynomial Module

namespace PT4FlagC

/-! ## 1. A point of affine space that is isolated among the common zeros of `E` polynomials needs `E` at least the number of the variables -/

/-- The ideal of a point of affine `N`-space has height at least `N`. -/
theorem le_height_point {σ : Type} [Fintype σ] {K : Type} [Field K] (p : σ → K) :
    (Fintype.card σ : ℕ∞) ≤ (vanishingIdeal K {p} : Ideal (MvPolynomial σ K)).height := by
  classical
  let e := Fintype.equivFin σ
  let φ : ℕ → (MvPolynomial σ K →ₐ[K] MvPolynomial σ K) := fun j => aeval fun i => if (e i : ℕ) < j then C (p i) else X i
  have hφ : ∀ j i, φ j (X i) = if (e i : ℕ) < j then C (p i) else X i := fun j i => aeval_X _ _
  have hC : ∀ j a, φ j (C a) = C a := fun j a => (φ j).commutes a
  let P : ℕ → Ideal (MvPolynomial σ K) := fun j => RingHom.ker (φ j)
  have hmem : ∀ j f, f ∈ P j ↔ φ j f = 0 := fun j f => RingHom.mem_ker
  have hP : ∀ j, (P j).IsPrime := fun j => RingHom.ker_isPrime _
  have hstep : ∀ j, j < Fintype.card σ → P j < P (j + 1) := by
    intro j hj
    have hcomp : (φ (j + 1)).comp (φ j) = φ (j + 1) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, hφ, hφ]
      by_cases h : (e i : ℕ) < j
      · rw [ite_eq_left h, ite_eq_left (by omega), hC]
      · rw [ite_eq_right h, hφ]
    refine lt_of_le_of_ne (fun f hf => ?_) (fun h => ?_)
    · rw [hmem] at hf ⊢
      have := AlgHom.congr_fun hcomp f
      rw [AlgHom.comp_apply, hf, map_zero] at this
      exact this.symm
    · let i := e.symm ⟨j, hj⟩
      have hi : (e i : ℕ) = j := by simp [i]
      have h1 : X i - C (p i) ∈ P (j + 1) := by
        rw [hmem, map_sub, hφ, hC, ite_eq_left (by omega), sub_self]
      rw [← h, hmem, map_sub, hφ, hC, ite_eq_right (by omega)] at h1
      have h2 := congrArg (eval fun _ => p i + 1) (sub_eq_zero.1 h1)
      rw [eval_X, eval_C] at h2
      exact one_ne_zero (add_eq_left.1 h2)
  have hle : ∀ j : ℕ, j ≤ Fintype.card σ → (j : ℕ∞) ≤ (P j).height := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have := hP j
      have := hP (j + 1)
      have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (hstep j (by omega))
      push_cast
      exact (add_le_add_left (ih (by omega)) 1).trans h1
  refine (hle _ le_rfl).trans (Ideal.height_mono fun f hf => ?_)
  rw [mem_vanishingIdeal_singleton_iff]
  rw [hmem] at hf
  have hcomp : (aeval p : MvPolynomial σ K →ₐ[K] K).comp (φ (Fintype.card σ)) = aeval p := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, hφ, ite_eq_left (e i).2, aeval_X, aeval_C]
    rfl
  have := AlgHom.congr_fun hcomp f
  rw [AlgHom.comp_apply, hf, map_zero] at this
  exact this.symm

/-- If a point is, near itself in the Zariski topology, the only common zero of `E` polynomials in `N` variables over an algebraically closed field, then
`N ≤ E`. -/
theorem card_le_of_isolated {σ κ : Type} [Fintype σ] [Fintype κ] {K : Type} [Field K] [IsAlgClosed K] (f : κ → MvPolynomial σ K) (p : σ → K)
    (hp : ∀ k, eval p (f k) = 0) (h : MvPolynomial σ K) (hh : eval p h ≠ 0)
    (hiso : ∀ z, (∀ k, eval z (f k) = 0) → eval z h ≠ 0 → z = p) : Fintype.card σ ≤ Fintype.card κ := by
  classical
  have hev : ∀ (z : σ → K) (q : MvPolynomial σ K), aeval z q = eval z q := fun z q => by rw [aeval_eq_eval]
  let I : Ideal (MvPolynomial σ K) := Ideal.span (Set.range f)
  let m : Ideal (MvPolynomial σ K) := vanishingIdeal K {p}
  have hmin : m ∈ I.minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.span_le.2 ?_⟩, fun q hq hqm g hg => ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact (mem_vanishingIdeal_singleton_iff p _).2 (by rw [hev]; exact hp k)
    · obtain ⟨hqp, hIq⟩ := hq
      have h1 : g * h ∈ vanishingIdeal K (zeroLocus K q) := by
        intro z hz
        rw [map_mul]
        by_cases hzh : aeval z h = 0
        · rw [hzh, mul_zero]
        · have hzp : z = p := hiso z (fun k => by rw [← hev]; exact hz _ (hIq (Ideal.subset_span ⟨k, rfl⟩))) (by rw [← hev]; exact hzh)
          rw [hzp, (mem_vanishingIdeal_singleton_iff p g).1 hg, zero_mul]
      rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus q] at h1
      exact (hqp.mem_or_mem h1).resolve_right fun hhq => hh (by
        rw [← hev]; exact (mem_vanishingIdeal_singleton_iff p h).1 (hqm hhq))
  have h1 := Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_range f) hmin
  have h2 := le_height_point p
  have h3 : (Set.range f).ncard ≤ Fintype.card κ := by
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have h4 := h2.trans h1
  exact le_trans (by exact_mod_cast h4) h3

/-! ## 2. The count for incidence tables -/

section inc
variable {ι Φ : Type} [Fintype ι] [Fintype Φ] {r : ℕ}

/-- the coordinates of all points and all forms -/
def pt (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) : (ι ⊕ Φ) × Fin r → ℂ := fun s => Sum.elim x a s.1 s.2

/-- points and forms are equivalent: one linear isomorphism and one factor for each point and each form -/
def Equivalent (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) (x' : ι → Fin r → ℂ) (a' : Φ → Fin r → ℂ) : Prop :=
  ∃ (g : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ)) (c : ι → ℂ) (d : Φ → ℂ), (∀ i, c i ≠ 0 ∧ x' i = c i • g (x i)) ∧
    ∀ F, d F ≠ 0 ∧ ∀ y, a' F ⬝ᵥ g y = d F * (a F ⬝ᵥ y)

/-- the graph on the points and the forms: a point and a form are joined if the form is not zero at the point -/
def offGraph (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) : SimpleGraph (ι ⊕ Φ) where
  Adj u v := (∃ i F, u = .inl i ∧ v = .inr F ∧ a F ⬝ᵥ x i ≠ 0) ∨ (∃ i F, v = .inl i ∧ u = .inr F ∧ a F ⬝ᵥ x i ≠ 0)
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨i, F, h1, h2, _⟩ | ⟨i, F, h1, h2, _⟩ <;> rw [h1] at h2 <;> exact absurd h2 (by simp)⟩

/-- the value of a form at a point, as a polynomial -/
noncomputable def val (F : Φ) (i : ι) : MvPolynomial ((ι ⊕ Φ) × Fin r) ℂ := ∑ k, X (.inr F, k) * X (.inl i, k)

omit [Fintype ι] [Fintype Φ] in
theorem eval_val (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) (F : Φ) (i : ι) : eval (pt x a) (val F i) = a F ⬝ᵥ x i := by
  simp [val, pt, dotProduct]

/-- the normalizing equation of an edge -/
noncomputable def edgePoly (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) : ι ⊕ Φ → ι ⊕ Φ → MvPolynomial ((ι ⊕ Φ) × Fin r) ℂ
  | .inl i, .inr F => val F i - C (a F ⬝ᵥ x i)
  | .inr F, .inl i => val F i - C (a F ⬝ᵥ x i)
  | _, _ => 0

/-- **The count.** Let points `x` and forms `a` in dimension `r` be given, such that the points span and the graph `offGraph` is connected. Suppose that `(x, a)` has a
Zariski neighbourhood `h ≠ 0` in which each complex solution of the same incidence equations is equivalent to `(x, a)`. Then the number of the incidences is at least
`(r - 1) (number of points + number of forms) - (r^2 - 1)`. -/
theorem count (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) (hx : Submodule.span ℂ (Set.range x) = ⊤) (hG : (offGraph x a).Connected)
    (h : MvPolynomial ((ι ⊕ Φ) × Fin r) ℂ) (hh : eval (pt x a) h ≠ 0)
    (hU : ∀ x' a', (∀ F i, a F ⬝ᵥ x i = 0 → a' F ⬝ᵥ x' i = 0) → eval (pt x' a') h ≠ 0 → Equivalent x a x' a') :
    r * (Fintype.card ι + Fintype.card Φ) + 1 ≤ Nat.card {p : Φ × ι // a p.1 ⬝ᵥ x p.2 = 0} + r ^ 2 + (Fintype.card ι + Fintype.card Φ) := by
  classical
  -- a basis among the points
  obtain ⟨κ, b0, hb0i, hb0s, hb0l⟩ := exists_linearIndependent' ℂ x
  have hκ : Finite κ := Finite.of_injective b0 hb0i
  have : Fintype κ := Fintype.ofFinite κ
  have hκc : Fintype.card κ = r := by
    have h1 := finrank_span_eq_card hb0l
    rw [hb0s, hx, finrank_top, Module.finrank_fin_fun] at h1
    exact h1.symm
  let eκ : Fin r ≃ κ := (Fintype.equivFinOfCardEq hκc).symm
  let b : Fin r → ι := b0 ∘ eκ
  have hbs : ⊤ ≤ Submodule.span ℂ (Set.range (x ∘ b)) := by
    have : Set.range (x ∘ b) = Set.range (x ∘ b0) := by
      rw [show x ∘ b = (x ∘ b0) ∘ eκ from rfl, eκ.surjective.range_comp]
    rw [this, hb0s, hx]
  -- a spanning tree
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have : Fintype T.edgeSet := Fintype.ofFinite _
  have hTc := hT.card_edgeFinset
  rw [SimpleGraph.edgeFinset_card, Fintype.card_sum] at hTc
  let I := {p : Φ × ι // a p.1 ⬝ᵥ x p.2 = 0}
  let f : I ⊕ ((Fin r × Fin r) ⊕ T.edgeSet) → MvPolynomial ((ι ⊕ Φ) × Fin r) ℂ :=
    Sum.elim (fun p => val p.1.1 p.1.2) (Sum.elim (fun q => X (.inl (b q.1), q.2) - C (x (b q.1) q.2))
      (fun e => edgePoly x a (Quot.out e.1).1 (Quot.out e.1).2))
  have hedge : ∀ x' a', (∀ e : T.edgeSet, eval (pt x' a') (edgePoly x a (Quot.out e.1).1 (Quot.out e.1).2) = 0) →
      ∀ i F, T.Adj (.inl i) (.inr F) → a' F ⬝ᵥ x' i = a F ⬝ᵥ x i := by
    intro x' a' he i F hadj
    have h1 := he ⟨s(.inl i, .inr F), hadj⟩
    have h2 : s((Quot.out s((.inl i : ι ⊕ Φ), (.inr F : ι ⊕ Φ))).1, (Quot.out s((.inl i : ι ⊕ Φ), (.inr F : ι ⊕ Φ))).2) = s(.inl i, .inr F) :=
      Quot.out_eq _
    rw [Sym2.eq_iff] at h2
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · simp only [h3, h4, edgePoly, map_sub, eval_val, eval_C] at h1
      exact sub_eq_zero.1 h1
    · simp only [h3, h4, edgePoly, map_sub, eval_val, eval_C] at h1
      exact sub_eq_zero.1 h1
  have key := card_le_of_isolated f (pt x a)
    (by
      rintro (p | q | e)
      · simp only [f, Sum.elim_inl, eval_val]; exact p.2
      · simp [f, pt]
      · simp only [f, Sum.elim_inr]
        generalize (Quot.out e.1).1 = u
        generalize (Quot.out e.1).2 = w
        rcases u with i | F <;> rcases w with i' | F' <;> simp [edgePoly, eval_val])
    h hh
    (by
      intro z hz hzh
      let x' : ι → Fin r → ℂ := fun i k => z (.inl i, k)
      let a' : Φ → Fin r → ℂ := fun F k => z (.inr F, k)
      have hzp : z = pt x' a' := by funext ⟨s, k⟩; cases s <;> rfl
      rw [hzp] at hz hzh ⊢
      obtain ⟨g, c, d, hc, hd⟩ := hU x' a' (fun F i hFi => by
        have := hz (.inl ⟨(F, i), hFi⟩)
        simpa only [f, Sum.elim_inl, eval_val] using this) hzh
      have hbas : ∀ j, x' (b j) = x (b j) := fun j => by
        funext k
        have := hz (.inr (.inl (j, k)))
        simp only [f, Sum.elim_inr, Sum.elim_inl, map_sub, eval_X, eval_C] at this
        exact sub_eq_zero.1 this
      have htree := hedge x' a' fun e => by simpa only [f, Sum.elim_inr] using hz (.inr (.inr e))
      -- the factors agree along the tree
      let ψ : ι ⊕ Φ → ℂ := Sum.elim c fun F => (d F)⁻¹
      have hstep : ∀ i F, T.Adj (.inl i) (.inr F) → c i = (d F)⁻¹ := by
        intro i F hadj
        have h1 := htree i F hadj
        rw [(hc i).2, dotProduct_smul, (hd F).2, smul_eq_mul] at h1
        have h2 : a F ⬝ᵥ x i ≠ 0 := by
          rcases hTG hadj with ⟨i', F', e1, e2, e3⟩ | ⟨i', F', e1, e2, e3⟩
          · rw [Sum.inl.injEq] at e1; rw [Sum.inr.injEq] at e2; rw [e1, e2]; exact e3
          · exact absurd e1 (by simp)
        have h3 : c i * d F = 1 := mul_right_cancel₀ h2 (by rw [one_mul, mul_assoc]; exact h1)
        exact eq_inv_of_mul_eq_one_left h3
      have hψ : ∀ u w, T.Adj u w → ψ u = ψ w := by
        intro u w hadj
        rcases hTG hadj with ⟨i, F, e1, e2, _⟩ | ⟨i, F, e1, e2, _⟩
        · subst e1; subst e2; exact hstep i F hadj
        · subst e1; subst e2; exact (hstep i F hadj.symm).symm
      have hconst : ∀ u w, ψ u = ψ w := by
        intro u w
        obtain ⟨q⟩ := hT.1.preconnected u w
        induction q with
        | nil => rfl
        | cons hadj _ ih => exact (hψ _ _ hadj).trans ih
      -- so the linear map is a scalar
      have hg : ∀ (i₀ : ι) (y : Fin r → ℂ), g y = (c i₀)⁻¹ • y := by
        intro i₀ y
        have hy : y ∈ Submodule.span ℂ (Set.range (x ∘ b)) := hbs trivial
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨j, rfl⟩ := hy
          have h1 := (hc (b j)).2
          rw [hbas] at h1
          have h2 : c (b j) = c i₀ := hconst (.inl (b j)) (.inl i₀)
          rw [h2] at h1
          show g (x (b j)) = (c i₀)⁻¹ • x (b j)
          rw [eq_inv_smul_iff₀ (hc i₀).1]; exact h1.symm
        | zero => simp
        | add y z _ _ h1 h2 => rw [map_add, h1, h2, smul_add]
        | smul t y _ h1 => rw [map_smul, h1, smul_comm]
      have hx' : x' = x := by
        funext i
        rw [(hc i).2, hg i, smul_smul, mul_inv_cancel₀ (hc i).1, one_smul]
      have ha' : a' = a := by
        funext F
        rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
        · have h1 : (⊤ : Submodule ℂ (Fin r → ℂ)) = ⊥ := by rw [← hx, Set.range_eq_empty, Submodule.span_empty]
          have h2 : a' F - a F ∈ (⊥ : Submodule ℂ (Fin r → ℂ)) := by rw [← h1]; trivial
          exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 h2)
        · apply dotProduct_eq
          intro y
          have h1 := (hd F).2 (c i₀ • y)
          rw [hg i₀, smul_smul, inv_mul_cancel₀ (hc i₀).1, one_smul, dotProduct_smul, smul_eq_mul, ← mul_assoc] at h1
          have h2 : c i₀ = (d F)⁻¹ := hconst (.inl i₀) (.inr F)
          rw [h1, h2, mul_inv_cancel₀ (hd F).1, one_mul]
      rw [hx', ha'])
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at key
  rw [Nat.card_eq_fintype_card]
  have e1 : (Fintype.card ι + Fintype.card Φ) * r = r * (Fintype.card ι + Fintype.card Φ) := Nat.mul_comm _ _
  have e2 : r * r = r ^ 2 := by ring
  have e3 : Fintype.card I = Fintype.card {p : Φ × ι // a p.1 ⬝ᵥ x p.2 = 0} := rfl
  omega

end inc

end PT4FlagC

#print axioms PT4FlagC.le_height_point
#print axioms PT4FlagC.card_le_of_isolated
#print axioms PT4FlagC.count
