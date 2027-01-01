/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

## Hand proof

This is the short proof of Proposition 12.9. Suppose that the slack ideal I of P is toric: it is the kernel of the map that carries X_{F,i} to the monomial t^A with the exponent vector A = A_{F,i} in Z^m. Consider matrices with a row for each facet and a column for each vertex that are 0 exactly at the incidences. For such a matrix, all elements of I are 0 at its entries if and only if its rank is at most 5. This follows from the definition of I by the 6 x 6 minors and the saturation.

(a) The polytope P is projectively unique and not a pyramid.

1. Normal form. Let σ be the matrix of the numbers a_F(x_i). Choose five vertices whose vectors are a basis and a spanning tree of the graph Γ that joins a facet and a vertex if the vertex is not on the facet, as in Proposition 12.8. A matrix of the kind above whose entries on the tree are not 0 can be normalized: multiply the rows and the columns by factors such that the entries on the tree agree with σ. If the factor at one node is 1, the tree gives all factors, and they are continuous functions of the matrix.

2. Factorization. The five chosen columns of σ are independent, because the forms a_F span the dual space. Let M be a matrix of rank at most 5 whose five chosen columns are independent. Then M is the matrix of numbers a'_F(x'_i) for exactly one choice of forms and vectors in which the chosen vectors are x'_i = x_i: the row F gives a'_F on the basis, and x'_i has the coordinates of the column i in the chosen columns. The coordinates come from a square system with a determinant that is not 0. So this factorization depends continuously on M.

3. Weights. For a real vector s of length m multiply the entry σ_{F,i} by exp(A_{F,i} . s). All elements of I are 0 at the new matrix too: the substitution of exp(A_{F,i} . s) X_{F,i} for X_{F,i} corresponds to the substitution of exp(s_j) t_j for t_j in the Laurent ring, so it carries I into I. So the new matrix has rank at most 5, and its normal form has rank at most 5. For small s the normal form is close to σ, and its chosen columns are independent. By 2 it gives a real solution of the normalized system close to the point p of P. By Proposition 12.8 (a) this solution is p. So the normal form is σ, and the factors exp(A_{F,i} . s) are products of a row factor and a column factor.

4. Binomials. Let F_1, i_1, F_2, i_2, ..., F_k, i_k, F_1 be a closed walk in Γ. By 3 the product of the factors exp(A . s) at the pairs (F_j, i_j) is equal to the product at the pairs (F_(j+1), i_j), for all small s. So the sums of the exponent vectors are equal, and the binomial
 X_{F_1,i_1} ... X_{F_k,i_k} - X_{F_2,i_1} ... X_{F_1,i_k}
 is in I.

5. Complex systems. Let a complex system for P be given for which the product h of all numbers a'_F(x'_i) with p_i not on F is not 0. Its matrix has rank at most 5, so the binomials of 4 are 0 at it. They stay 0 after a normalization. An edge of Γ that is not in the tree closes a walk with a path in the tree. The binomial of this walk gives the entry at this edge. So after the normalization all entries agree with σ. Scale the forms and vectors in the same way. The five chosen vectors are independent, because the five columns of σ are. So a linear change of basis, with the inverse change of the forms, moves the chosen vectors to the vectors x_i. By the uniqueness in 2 the system is then the point p. So the complex system is equivalent to p, P is isolated over C with the polynomial h, and Theorem 1.5 (b) gives (1.1).

(b) Put all t_j = 1. All monomials are 1, so all elements of I are 0 at the matrix with the entry 1 for each pair of a facet and a vertex that is not on it, and 0 for the other pairs. So this matrix has rank at most 5, and at most five rows are a basis of the row space. A column is determined by its entries in these rows, because every other row is a combination of them. So there are at most 2^5 = 32 different columns. Different vertices have different columns, because a vertex is determined by the facets that contain it. So a 4-polytope with a toric slack ideal has at most 32 vertices. By Proposition 12.7 the polytope P(t, t) has 6t^2 + 186t + 1201 vertices, which is more than 32. So its slack ideal is not toric.

## Fidelity statement

The printed statement (Proposition 12.9):

**(a)** Let $P$ be a projectively unique $4$-polytope that is not a pyramid. If the slack ideal of $P$ is toric, then $P$ satisfies (1.1).

**(b)** For each $t\ge1$ the slack ideal of $P(t,t)$ is not toric.

The Lean statement and all differences:

- `prop_slack_toric_short` has the statement of `UniquePolytopes.prop_slack_toric`, which is part (a), word for word. `prop_slack_not_short` has the statement of `UniquePolytopes.prop_slack_not`, which is part (b) for `t ≥ 193`, word for word. The last lines of this file check this.
- `prop_slack_not_printed` is part (b) as printed, for each `t ≥ 1`. So it is stronger than `UniquePolytopes.prop_slack_not`.
- `toric_vertices_le` is the bound of 32 vertices in the proof of (b).
- `slackIdeal v` contains the complex polynomials h for which the product of h and a power of the product of all unknowns is in the ideal of the 6 x 6 minors. The paper says "the product of h and some monomial". Both conditions are the same: each monomial divides a power of the product of all unknowns, and that power is a monomial.
- The minors are taken for all lists of six rows and six columns. Lists with a repeated row or column give the minor 0, and another order changes only the sign.
- `IsToric I` says that I is the kernel of the map that carries each unknown to a monomial with an integer exponent vector, for some number of variables t_j.
- (1.1) is stated as `4 * (f0 v + f3 v) ≤ f03 v + 24`, without a difference.
- `IsPab t t P` says that `P` is the list of the vertices of P(t, t), made as in the paper.
- Steps 3 and 4 in Lean are a small variation: the vector s has only one coordinate s_j that is not 0, and the logarithms of the row and column factors are linear in s_j. This gives the equality of the exponent sums for one j at a time. Step 5 compares the matrix of the complex system with σ through the paths of the tree, without a separate normal form.
- AI reader verdict for `prop_slack_toric_short`: SAME. Compared with part (a).
- AI reader verdict for `prop_slack_not_short`: WEAKER. Missing from part (b): the numbers t from 1 to 192. `ShortProofs.Slack.prop_slack_not_printed` has part (b) for each t >= 1.

## Results used

Facts from other parts of the library: the existence of the five vertices and of the tree, Proposition 12.8 (a), Theorem 1.5 (b), the number of vertices of P(t, t), the fact that all elements of the slack ideal are 0 at the matrix of a complex system with h ≠ 0, the fact that two complex systems whose matrices differ by row and column factors are equivalent, and the fact that a vertex is the only common vertex of the facets that contain it.
-/

namespace ShortProofs.Slack

open Module Topology MvPolynomial PL.F2 PL.U3 PT4Fin PT4FlagP
open PU6 (IsPolytope ProjectivelyUnique)
open PL.U1 (f0 f3 f03)

noncomputable section

set_option maxHeartbeats 1200000

/- A common minor selection argument for the real and binary matrices. -/
private theorem selectMinor {K I : Type} [Field K] [Finite I] {k : ℕ}
    (x : Fin k → I → K) (hx : LinearIndependent K x) :
    ∃ r : Fin k → I, (Matrix.of fun j l => x l (r j)).det ≠ 0 := by
  classical
  let := Fintype.ofFinite I
  let M : Matrix I (Fin k) K := Matrix.of fun i j => x j i
  obtain ⟨κ, b, hb, hs, hl⟩ := exists_linearIndependent' K M.row
  let : Fintype κ := Fintype.ofInjective b hb
  have hcard : Fintype.card κ = k := by
    have hc : M.rank = finrank K (Submodule.span K (Set.range x)) :=
      M.rank_eq_finrank_span_cols
    rw [finrank_span_eq_card hx, Fintype.card_fin, M.rank_eq_finrank_span_row,
      ← hs, finrank_span_eq_card hl] at hc
    exact hc
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨b ∘ e, fun hd => ?_⟩
  obtain ⟨a, ha, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hd
  refine ha (funext (Fintype.linearIndependent_iff.1 (hl.comp e e.injective) a ?_))
  funext j
  rw [Finset.sum_apply]
  exact congrFun hz j

/- Tree normalization in logarithmic coordinates. -/
private theorem treeSums {V : Type} [Finite V] (T : SimpleGraph V)
    (hT : T.IsTree) (o : V) (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    ∃ d : V → ℝ, d o = 0 ∧ ∀ u v, T.Adj u v → d u + d v = w u v := by
  classical
  let := Fintype.ofFinite V
  let : Fintype T.edgeSet := Fintype.ofFinite _
  let ends : T.edgeSet → V × V := fun e => Quot.out e.1
  let L : (V → ℝ) →ₗ[ℝ] ℝ × (T.edgeSet → ℝ) :=
    { toFun := fun d => (d o, fun e => d (ends e).1 + d (ends e).2)
      map_add' := by
        intro d f
        refine Prod.ext rfl (funext fun e => ?_)
        change (d (ends e).1 + f (ends e).1) + (d (ends e).2 + f (ends e).2) =
          (d (ends e).1 + d (ends e).2) + (f (ends e).1 + f (ends e).2)
        ring
      map_smul' := by
        intro t d
        refine Prod.ext rfl (funext fun e => ?_)
        exact (mul_add t (d (ends e).1) (d (ends e).2)).symm }
  have pair (u v : V) (h : T.Adj u v) :
      (ends ⟨s(u,v), h⟩ = (u,v)) ∨ (ends ⟨s(u,v), h⟩ = (v,u)) := by
    let e : T.edgeSet := ⟨s(u,v), h⟩
    have he : s((ends e).1, (ends e).2) = s(u,v) := Quot.out_eq _
    rw [Sym2.eq_iff] at he
    rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · left; apply Prod.ext <;> first | exact h₁ | exact h₂
    · right; apply Prod.ext <;> first | exact h₁ | exact h₂
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    have ho : d o = 0 := congrArg Prod.fst hd
    have step (u v : V) (h : T.Adj u v) : d u + d v = 0 := by
      let e : T.edgeSet := ⟨s(u,v), h⟩
      have he : d (ends e).1 + d (ends e).2 = 0 := congrFun (congrArg Prod.snd hd) e
      rcases pair u v h with H | H
      · rw [show ends e = (u,v) from H] at he
        exact he
      · rw [show ends e = (v,u) from H, add_comm] at he
        exact he
    funext v
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).1
      (hT.connected.preconnected o v)
    change d v = 0
    induction path with
    | refl => exact ho
    | tail _ h ih =>
      have H := step _ _ h
      rwa [ih, zero_add] at H
  have hdim : finrank ℝ (V → ℝ) = finrank ℝ (ℝ × (T.edgeSet → ℝ)) := by
    have he := hT.card_edgeFinset
    rw [SimpleGraph.edgeFinset_card] at he
    simp only [finrank_prod, finrank_self, finrank_fintype_fun_eq_card]
    omega
  obtain ⟨d, hd⟩ := (LinearEquiv.ofInjectiveOfFinrankEq L hinj hdim).surjective
    (0, fun e => w (ends e).1 (ends e).2)
  change L d = (0, fun e => w (ends e).1 (ends e).2) at hd
  refine ⟨d, congrArg Prod.fst hd, fun u v h => ?_⟩
  let e : T.edgeSet := ⟨s(u,v), h⟩
  have he : d (ends e).1 + d (ends e).2 = w (ends e).1 (ends e).2 :=
    congrFun (congrArg Prod.snd hd) e
  rcases pair u v h with H | H
  · rw [show ends e = (u,v) from H] at he
    exact he
  · rw [show ends e = (v,u) from H, add_comm, hw] at he
    exact he

variable {ι : Type} {v : ι → Fin 4 → ℝ}

/- Weights. Replace each unknown X_j by e^(A_j . s) X_j. In the Laurent ring this is the substitution of
   e^(s_i) t_i for t_i, so it preserves the kernel of X_j to t^(A_j). Hence the zeros of the kernel stay zeros
   when the entry j is multiplied by e^(A_j . s). -/
private theorem weightShift {σ : Type} {n : ℕ} (A : σ → Fin n → ℤ) (S : σ → ℂ)
    (hS : ∀ g, tw A (fun _ => 1) g = 0 → eval S g = 0) (s : Fin n → ℝ) (f : MvPolynomial σ ℂ)
    (hf : tw A (fun _ => 1) f = 0) :
    eval (fun j => S j * chi s (Multiplicative.ofAdd (A j))) f = 0 := by
  let c : σ → ℂ := fun j => chi s (Multiplicative.ofAdd (A j))
  let replace : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ := aeval fun j => c j • X j
  let scaleT : Multiplicative (Fin n → ℤ) →* LR n :=
    { toFun := fun m => AddMonoidAlgebra.single m.toAdd (chi s m)
      map_one' := by rw [MonoidHom.map_one, toAdd_one]; rfl
      map_mul' := fun a b => by rw [AddMonoidAlgebra.single_mul_single, MonoidHom.map_mul, toAdd_mul] }
  let move : LR n →ₐ[ℂ] LR n := AddMonoidAlgebra.lift ℂ (LR n) (Fin n → ℤ) scaleT
  have commute : (tw A (fun _ => 1)).comp replace = move.comp (tw A (fun _ => 1)) := by
    apply MvPolynomial.algHom_ext
    intro j
    have e : move (AddMonoidAlgebra.single (A j) 1) = AddMonoidAlgebra.single (A j) (c j) := by
      change AddMonoidAlgebra.lift ℂ (LR n) (Fin n → ℤ) scaleT _ = _
      rw [AddMonoidAlgebra.lift_single, one_smul]
      rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, map_smul, tw, aeval_X, e,
      AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have values : (aeval (fun j => S j * c j) : MvPolynomial σ ℂ →ₐ[ℂ] ℂ) = (aeval S).comp replace := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, aeval_X, aeval_X, map_smul, aeval_X, smul_eq_mul, mul_comm]
  have kernel : tw A (fun _ => 1) (replace f) = 0 := by
    have h := AlgHom.congr_fun commute f
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hf, map_zero] at h
    exact h
  have h := AlgHom.congr_fun values f
  rw [AlgHom.comp_apply, aeval_eq_eval, aeval_eq_eval] at h
  exact h.trans (hS _ kernel)

/- Setting every t_j = 1 : the kernel vanishes at the point with all coordinates 1. -/
private theorem allOnes {σ : Type} {n : ℕ} (A : σ → Fin n → ℤ) (f : MvPolynomial σ ℂ)
    (hf : tw A (fun _ => 1) f = 0) : eval (fun _ => (1 : ℂ)) f = 0 := by
  have h : (aeval (fun _ => (1 : ℂ)) : MvPolynomial σ ℂ →ₐ[ℂ] ℂ) =
      (AddMonoidAlgebra.lift ℂ ℂ (Fin n → ℤ) 1).comp (tw A (fun _ => 1)) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, tw, aeval_X, aeval_X, AddMonoidAlgebra.lift_single, one_smul]
    rfl
  have e := AlgHom.congr_fun h f
  rw [AlgHom.comp_apply, hf, map_zero, aeval_eq_eval] at e
  exact e

/- Vanishing of the six by six minors at a real point of the ideal. -/
private theorem zeroMinors (m : Fct v → ι → ℝ)
    (hi : ∀ F i, i ∈ F.1 → m F i = 0)
    (hz : ∀ f ∈ slackIdeal v, eval (fun p : NI v => (m p.1.1 p.1.2 : ℂ)) f = 0)
    (r : Fin 6 → Fct v) (c : Fin 6 → ι) :
    (Matrix.of fun j l => m (r j) (c l)).det = 0 := by
  classical
  have h : ((symSlack v).submatrix r c).det ∈ slackIdeal v :=
    ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨r, c, rfl⟩⟩
  let z : NI v → ℂ := fun p => (m p.1.1 p.1.2 : ℂ)
  have hdet : eval z _ = 0 := hz _ h
  rw [RingHom.map_det] at hdet
  have he : (eval z).mapMatrix ((symSlack v).submatrix r c) =
      Complex.ofRealHom.mapMatrix (Matrix.of fun j l => m (r j) (c l)) := by
    ext j l
    change eval z (symSlack v (r j) (c l)) = (m (r j) (c l) : ℂ)
    by_cases hj : c l ∉ (r j).1
    · simp only [symSlack, dite_eq_left hj, eval_X, z]
    · simp only [symSlack, dite_eq_right hj, map_zero, hi (r j) (c l) (not_not.mp hj),
        Complex.ofReal_zero]
  rw [he, ← RingHom.map_det] at hdet
  exact Complex.ofReal_injective (hdet.trans Complex.ofReal_zero.symm)

/- Row and column scaling commutes with restriction to a square minor. -/
private theorem scaleMinor {I J : Type} {k : ℕ}
    (M m : I → J → ℝ) (u : I → ℝ) (z : J → ℝ)
    (h : ∀ i j, m i j = u i * M i j * z j)
    (r : Fin k → I) (c : Fin k → J)
    (hd : (Matrix.of fun a l => M (r a) (c l)).det = 0) :
    (Matrix.of fun a l => m (r a) (c l)).det = 0 := by
  have e : (Matrix.of fun a l => m (r a) (c l)) =
      Matrix.diagonal (u ∘ r) * (Matrix.of fun a l => M (r a) (c l)) *
        Matrix.diagonal (z ∘ c) := by
    ext a l
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact h (r a) (c l)
  rw [e, Matrix.det_mul, Matrix.det_mul, hd, mul_zero, zero_mul]

/- Coordinates obtained from the pivot rows work on all rows, by bordering. -/
private theorem recover {I J : Type} {k : ℕ} (m : I → J → ℝ)
    (R : Fin k → I) (B : Fin k → J)
    (D : Matrix (Fin k) (Fin k) ℝ) (hD : ∀ j l, D j l = m (R j) (B l))
    (hd : D.det ≠ 0)
    (hm : ∀ (r : Fin (k+1) → I) (c : Fin (k+1) → J),
      (Matrix.of fun j l => m (r j) (c l)).det = 0)
    (i : J) (a : Fin k → ℝ) (ha : D.mulVec a = fun j => m (R j) i) (F : I) :
    ∑ l, a l * m F (B l) = m F i := by
  obtain ⟨u, hu, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    (hm (Fin.cons F R) (Fin.cons i B))
  have hrow : m F i * u 0 + ∑ l : Fin k, m F (B l) * u l.succ = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun hz 0
  have hp : ∀ j : Fin k, m (R j) i * u 0 + ∑ l : Fin k, m (R j) (B l) * u l.succ = 0 := by
    intro j
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun hz j.succ
  have hz' : u 0 • a + (fun l : Fin k => u l.succ) = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero hd
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, ha]
    funext j
    change u 0 * m (R j) i + ∑ l, D j l * u l.succ = 0
    rw [mul_comm (u 0)]
    simp only [hD]
    exact hp j
  have hs (l : Fin k) : u l.succ = -(u 0 * a l) := by
    have h : u 0 * a l + u l.succ = 0 := congrFun hz' l
    linarith
  have hn : u 0 ≠ 0 := by
    intro h
    apply hu
    funext j
    change u j = 0
    refine Fin.cases h (fun l => ?_) j
    rw [hs, h, zero_mul, neg_zero]
  have he : (∑ l : Fin k, m F (B l) * u l.succ) = -(u 0 * ∑ l, a l * m F (B l)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [hs]; ring
  apply mul_left_cancel₀ hn
  rw [he] at hrow
  linear_combination -hrow

private theorem continuousSolve {k : ℕ} (D : ℝ → Matrix (Fin k) (Fin k) ℝ)
    (hD : ∀ j l, Continuous fun t => D t j l) (hd : (D 0).det ≠ 0)
    (z : ℝ → Fin k → ℝ) (hz : ∀ j, Continuous fun t => z t j) :
    ContinuousAt (fun t => ((D t)⁻¹).mulVec (z t)) 0 := by
  have hc : Continuous fun t => (D t).det :=
    Continuous.matrix_det (continuous_pi fun j => continuous_pi (hD j))
  have hadj (i j : Fin k) : Continuous fun t => (D t).adjugate i j := by
    simp only [Matrix.adjugate_apply]
    refine Continuous.matrix_det (continuous_pi fun a => continuous_pi fun b => ?_)
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact continuous_const
    · simp only [Matrix.updateRow_ne ha]
      exact hD a b
  have hu : Continuous (fun t => (D t).adjugate.mulVec (z t)) := by
    refine continuous_pi fun i => ?_
    change Continuous fun t => ∑ j, (D t).adjugate i j * z t j
    exact continuous_finsetSum _ fun j _ => (hadj i j).mul (hz j)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec]
  exact (hc.continuousAt.inv₀ hd).smul hu.continuousAt

variable [Fintype ι] {B : Fin 5 → ι} {T : SimpleGraph (ι ⊕ Fct v)}

/- Local rigidity for matrices already normalized on T. -/
private theorem fixedOnTree (hv : IsPolytope v) (hu : ProjectivelyUnique v)
    (N : IsNorm v B T) (h : Fct v → Dual ℝ (Eh 4))
    (hh : ∀ F i, 0 ≤ h F (hom v i) ∧ (h F (hom v i) = 0 ↔ i ∈ F.1))
    (m : ℝ → Fct v → ι → ℝ) (hc : ∀ F i, Continuous fun t => m t F i)
    (hm0 : ∀ F i, m 0 F i = h F (hom v i))
    (hsg : ∀ t F i, 0 ≤ m t F i ∧ (m t F i = 0 ↔ i ∈ F.1))
    (ht : ∀ t i F, T.Adj (.inl i) (.inr F) → m t F i = h F (hom v i))
    (hmin : ∀ t (r : Fin 6 → Fct v) (c : Fin 6 → ι),
      (Matrix.of fun j l => m t (r j) (c l)).det = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ F i, m t F i = h F (hom v i) := by
  classical
  have sep := forms_separate v (span_of_affine v hv.1) h
    (fun F => by ext i; exact (hh F i).2.symm)
  let x := hom v ∘ B
  have hli : LinearIndependent ℝ (fun l F => m 0 F (B l)) := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    refine Fintype.linearIndependent_iff.1 N.indep w ?_
    apply sep
    intro F
    rw [map_sum]
    have H := congrFun hw F
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hm0] at H
    simpa only [Function.comp_apply, map_smul, smul_eq_mul] using H
  obtain ⟨R, hR⟩ := selectMinor _ hli
  let D : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun t => Matrix.of fun j l => m t (R j) (B l)
  have hd : (D 0).det ≠ 0 := hR
  have hd' : Continuous fun t => (D t).det :=
    Continuous.matrix_det (continuous_pi fun j => continuous_pi fun l => hc (R j) (B l))
  let a : ℝ → ι → Fin 5 → ℝ := fun t i => ((D t)⁻¹).mulVec (fun j => m t (R j) i)
  have ha (t : ℝ) (dt : (D t).det ≠ 0) (i : ι) :
      (D t).mulVec (a t i) = fun j => m t (R j) i := by
    unfold a
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 dt),
      Matrix.one_mulVec]
  have repr (t : ℝ) (dt : (D t).det ≠ 0) (F : Fct v) (i : ι) :
      ∑ l, a t i l * m t F (B l) = m t F i :=
    recover (m t) R B (D t) (fun _ _ => rfl) dt (hmin t) i (a t i) (ha t dt i) F
  let Y : (Fin 5 → ℝ) → Eh 4 := fun w => ∑ l, w l • x l
  let y : ℝ → ι → Eh 4 := fun t i => Y (a t i)
  have hy0 : y 0 = hom v := by
    funext i
    apply sub_eq_zero.mp
    apply sep
    intro F
    rw [map_sub, sub_eq_zero]
    change h F (∑ l, a 0 i l • x l) = _
    simp only [map_sum, map_smul, smul_eq_mul, x, Function.comp_apply]
    simpa only [hm0] using repr 0 hd F i
  have hyc : ContinuousAt y 0 := by
    have hY : Continuous Y :=
      continuous_finsetSum _ fun l _ => (continuous_apply l).smul continuous_const
    refine continuousAt_pi.mpr fun i => ?_
    have hai : ContinuousAt (fun t => a t i) 0 :=
      continuousSolve D (fun j l => hc (R j) (B l)) hd
        (fun t j => m t (R j) i) (fun j => hc (R j) i)
    exact hY.continuousAt.comp hai
  have hlim : Filter.Tendsto y (𝓝 0) (𝓝 (hom v)) := by
    rw [← hy0]
    exact hyc
  have hspan : Submodule.span ℝ (Set.range (hom v ∘ B)) = ⊤ :=
    N.indep.span_eq_top_of_card_eq_finrank' (by rw [finrank_Eh, Fintype.card_fin])
  have hlocal := hlim.eventually
    (near_unique v hv hu h hh T N.tree.connected N.edge B hspan (B 0) (R 0))
  filter_upwards [hlocal, hd'.continuousAt.eventually_ne hd] with t hrig dt
  let β := basisOfLinearIndependentOfCardEqFinrank N.indep
    (by rw [finrank_Eh, Fintype.card_fin])
  let q : Fct v → Dual ℝ (Eh 4) := fun F => β.constr ℝ fun l => m t F (B l)
  have hq (F : Fct v) (l : Fin 5) : q F (x l) = m t F (B l) := by
    have he : β l = x l := by simp [β, x]
    unfold q
    rw [← he, Basis.constr_basis]
  have he (F : Fct v) (i : ι) : q F (y t i) = m t F i := by
    change q F (∑ l, a t i l • x l) = _
    simp only [map_sum, map_smul, hq, smul_eq_mul]
    exact repr t dt F i
  have hfix (l : Fin 5) : y t (B l) = hom v (B l) := by
    have hcol : (fun j => m t (R j) (B l)) = (D t).mulVec (Pi.single l 1) := by
      rw [Matrix.mulVec_single_one] <;> rfl
    have hunit : a t (B l) = Pi.single l 1 := by
      unfold a
      rw [hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 dt),
        Matrix.one_mulVec]
    change (∑ k, a t (B l) k • x k) = x l
    rw [hunit, Finset.sum_eq_single l]
    · simp
    · intro k _ hk
      simp [Pi.single_apply, hk, Ne.symm hk]
    · simp
  obtain ⟨ey, eqf⟩ := hrig q (fun F i => by rw [he]; exact hsg t F i)
    hfix (fun i F hadj => by rw [he]; exact ht t i F hadj)
  intro F i
  rw [← he, ey, eqf]

variable {n : ℕ}

/- Work one coordinate at a time. The logarithms of the factors are linear
   in t, so continuity of normalization needs no choice of varying paths. -/
private theorem splitCoordinate (hv : IsPolytope v) (hu : ProjectivelyUnique v)
    (N : IsNorm v B T) (h : Fct v → Dual ℝ (Eh 4))
    (hh : ∀ F i, 0 ≤ h F (hom v i) ∧ (h F (hom v i) = 0 ↔ i ∈ F.1))
    (A : NI v → Fin n → ℤ)
    (hA : ∀ f, f ∈ slackIdeal v ↔ tw A (fun _ => 1) f = 0)
    (hS : ∀ f ∈ slackIdeal v, eval (fun p : NI v => (h p.1.1 (hom v p.1.2) : ℂ)) f = 0)
    (j : Fin n) :
    ∃ d : ι ⊕ Fct v → ℝ, d (.inl (B 0)) = 0 ∧
      ∀ p : NI v, d (.inl p.1.2) + d (.inr p.1.1) = (A p j : ℝ) := by
  classical
  let w : Fct v → ι → ℝ := fun F i =>
    if hi : i ∉ F.1 then (A ⟨(F,i),hi⟩ j : ℝ) else 0
  let W : ι ⊕ Fct v → ι ⊕ Fct v → ℝ := fun u z =>
    match u, z with
    | .inl i, .inr F => w F i
    | .inr F, .inl i => w F i
    | _, _ => 0
  obtain ⟨d, hd, htree⟩ := treeSums T N.tree (.inl (B 0)) W
    (by intro u z; cases u <;> cases z <;> rfl)
  let S : NI v → ℂ := fun p => (h p.1.1 (hom v p.1.2) : ℂ)
  let M : ℝ → Fct v → ι → ℝ := fun t F i => h F (hom v i) * Real.exp (w F i * t)
  have minors (t : ℝ) (r : Fin 6 → Fct v) (c : Fin 6 → ι) :
      (Matrix.of fun a l => M t (r a) (c l)).det = 0 := by
    refine zeroMinors (M t) (fun F i hi => by
      unfold M; rw [(hh F i).2.2 hi, zero_mul]) ?_ r c
    intro f hf
    let s : Fin n → ℝ := fun l => if l = j then t else 0
    have he : (fun p : NI v => (M t p.1.1 p.1.2 : ℂ)) =
        fun p => S p * chi s (Multiplicative.ofAdd (A p)) := by
      funext p
      obtain ⟨⟨F,i⟩,hi⟩ := p
      have hs : (∑ l, (A ⟨(F,i),hi⟩ l : ℝ) * s l) = (A ⟨(F,i),hi⟩ j : ℝ) * t := by
        simp [s, mul_ite]
      change ((h F (hom v i) * Real.exp (w F i * t) : ℝ) : ℂ) =
        (h F (hom v i) : ℂ) * ((Real.exp (∑ l, (A ⟨(F,i),hi⟩ l : ℝ) * s l) : ℝ) : ℂ)
      rw [hs, Complex.ofReal_mul]
      simp only [w, dite_eq_left hi]
    rw [he]
    exact weightShift A S (fun g hg => hS g ((hA g).2 hg)) s f ((hA f).1 hf)
  let m : ℝ → Fct v → ι → ℝ := fun t F i =>
    h F (hom v i) * Real.exp ((w F i - (d (.inl i) + d (.inr F))) * t)
  let u : ℝ → Fct v → ℝ := fun t F => Real.exp (-(d (.inr F) * t))
  let z : ℝ → ι → ℝ := fun t i => Real.exp (-(d (.inl i) * t))
  have scale (t : ℝ) (F : Fct v) (i : ι) :
      m t F i = u t F * M t F i * z t i := by
    unfold m M u z
    rw [show (w F i - (d (.inl i) + d (.inr F))) * t =
        -(d (.inr F) * t) + w F i * t + -(d (.inl i) * t) by ring,
      Real.exp_add, Real.exp_add]
    ring
  have mdet (t : ℝ) (r : Fin 6 → Fct v) (c : Fin 6 → ι) :
      (Matrix.of fun a l => m t (r a) (c l)).det = 0 :=
    scaleMinor (M t) (m t) (u t) (z t) (scale t) r c (minors t r c)
  have hsg (t : ℝ) (F : Fct v) (i : ι) : 0 ≤ m t F i ∧ (m t F i = 0 ↔ i ∈ F.1) := by
    refine ⟨mul_nonneg (hh F i).1 (Real.exp_pos _).le, ?_⟩
    unfold m
    rw [mul_eq_zero, or_iff_left (Real.exp_pos _).ne', (hh F i).2]
  have ht (t : ℝ) (i : ι) (F : Fct v) (e : T.Adj (.inl i) (.inr F)) :
      m t F i = h F (hom v i) := by
    have he : d (.inl i) + d (.inr F) = w F i := htree _ _ e
    simp [m, he]
  have hnear := fixedOnTree hv hu N h hh m (by intros; unfold m; fun_prop)
    (by intros; simp [m]) hsg ht mdet
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let t := ε / 2
  have ht0 : 0 < t := half_pos hε
  have htε : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact half_lt_self hε
  refine ⟨d, hd, ?_⟩
  rintro ⟨⟨F,i⟩,hi⟩
  have hn : h F (hom v i) ≠ 0 := fun hz => hi ((hh F i).2.1 hz)
  have hexp : Real.exp ((w F i - (d (.inl i) + d (.inr F))) * t) = Real.exp 0 := by
    apply mul_left_cancel₀ hn
    rw [Real.exp_zero, mul_one]
    exact he t htε F i
  have hdif := (mul_eq_zero.1 (Real.exp_injective hexp)).resolve_right ht0.ne'
  exact (sub_eq_zero.mp hdif).symm.trans (by simp [w, hi])

/- Each step exchanges the alternating products and multiplies the new
   numerator by the traversed variable. -/
private theorem walkProducts (N : IsNorm v B T) (A : NI v → Fin n → ℤ)
    (d : Fin n → ι ⊕ Fct v → ℝ) (ho : ∀ j, d j (.inl (B 0)) = 0)
    (hd : ∀ j (p : NI v), d j (.inl p.1.2) + d j (.inr p.1.1) = (A p j : ℝ))
    (z : NI v → ℂ) (hz : ∀ p, z p ≠ 0)
    (u : ι ⊕ Fct v) (path : Relation.ReflTransGen T.Adj (.inl (B 0)) u) :
    ∃ (P Q : MvPolynomial (NI v) ℂ) (a b : Fin n → ℤ),
      eval z P ≠ 0 ∧ eval z Q ≠ 0 ∧
      tw A (fun _ => 1) P = AddMonoidAlgebra.single a 1 ∧
      tw A (fun _ => 1) Q = AddMonoidAlgebra.single b 1 ∧
      ∀ j, (a j : ℝ) - (b j : ℝ) = d j u := by
  have edge (s t : ι ⊕ Fct v) (hst : T.Adj s t) :
      ∃ p : NI v, ∀ j, d j s + d j t = (A p j : ℝ) := by
    obtain ⟨i,F,he,hi⟩ := N.edge s t hst
    refine ⟨⟨(F,i),hi⟩, fun j => ?_⟩
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hd j ⟨(F,i),hi⟩
    · rw [add_comm]; exact hd j ⟨(F,i),hi⟩
  induction path with
  | refl =>
    refine ⟨1,1,0,0,by simp,by simp,?_,?_,?_⟩
    · exact map_one (tw A (fun _ => 1))
    · exact map_one (tw A (fun _ => 1))
    · intro j; simp [ho]
  | tail _ e ih =>
    obtain ⟨P,Q,a,b,hP,hQ,hPa,hQb,hab⟩ := ih
    obtain ⟨p,hp⟩ := edge _ _ e
    refine ⟨X p * Q, P, A p + b, a, ?_, hP, ?_, hPa, ?_⟩
    · rw [map_mul, eval_X]; exact mul_ne_zero (hz p) hQ
    · rw [map_mul, hQb, tw, aeval_X, AddMonoidAlgebra.single_mul_single, one_mul]
    · intro j
      rw [Pi.add_apply, Int.cast_add]
      linarith [hp j, hab j]

/- The two paths and the last edge give a closed walk. Its binomial yields
   exactly the consistency equation for the two factors at that edge. -/
private theorem factors (N : IsNorm v B T) (A : NI v → Fin n → ℤ)
    (hA : ∀ f, f ∈ slackIdeal v ↔ tw A (fun _ => 1) f = 0)
    (d : Fin n → ι ⊕ Fct v → ℝ) (ho : ∀ j, d j (.inl (B 0)) = 0)
    (hd : ∀ j (p : NI v), d j (.inl p.1.2) + d j (.inr p.1.1) = (A p j : ℝ))
    (z : NI v → ℂ) (hz : ∀ p, z p ≠ 0) (hvz : ∀ f ∈ slackIdeal v, eval z f = 0) :
    ∃ g : ι ⊕ Fct v → ℂ, (∀ u, g u ≠ 0) ∧
      ∀ p : NI v, z p = g (.inr p.1.1) * g (.inl p.1.2) := by
  classical
  choose P Q a b hP hQ hPa hQb hab using fun u =>
    walkProducts N A d ho hd z hz u
      ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (N.tree.connected.preconnected _ u))
  refine ⟨fun u => eval z (P u) / eval z (Q u), fun u => div_ne_zero (hP u) (hQ u), ?_⟩
  intro p
  let s : ι ⊕ Fct v := .inr p.1.1
  let t : ι ⊕ Fct v := .inl p.1.2
  have hdeg : A p + (b s + b t) = a s + a t := by
    funext j
    have h : d j t + d j s = (A p j : ℝ) := hd j p
    have he : (A p j : ℝ) + ((b s j : ℝ) + b t j) = (a s j : ℝ) + a t j := by
      linarith [hab s j, hab t j]
    simp only [Pi.add_apply]
    exact_mod_cast he
  have binom : X p * (Q s * Q t) - P s * P t ∈ slackIdeal v := by
    rw [hA]
    simp only [map_sub, map_mul, hQb, hPa]
    rw [tw, aeval_X]
    simp only [AddMonoidAlgebra.single_mul_single, one_mul, hdeg, sub_self]
  have e := hvz _ binom
  simp only [map_sub, map_mul, eval_X] at e
  change z p = eval z (P s) / eval z (Q s) * (eval z (P t) / eval z (Q t))
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (hQ s) (hQ t))]
  exact sub_eq_zero.mp e

theorem prop_slack_toric_short {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v)
    (hnp : ¬ IsPyramid v) (hT : IsToric (slackIdeal v)) : 4 * (f0 v + f3 v) ≤ f03 v + 24 := by
  classical
  unfold f0 f3 f03
  rw [Nat.card_eq_fintype_card (α := ι)]
  apply flag_inequality v hv hnp
  apply ComplexUnique.isolated
  obtain ⟨B,T,N⟩ := exists_norm v hv hnp
  obtain ⟨b,a,hf⟩ := exists_forms v
  obtain ⟨n,A,hker⟩ := hT
  have hA : ∀ f, f ∈ slackIdeal v ↔ tw A (fun _ => 1) f = 0 := by
    intro f; rw [hker]; rfl
  let h : Fct v → Dual ℝ (Eh 4) := fun F => lin (b F, a F)
  have he (F : Fct v) (i : ι) : h F (hom v i) = b F + ∑ k, a F k * v i k := by
    simp [h, hom, lin_apply]
  have hh : ∀ F i, 0 ≤ h F (hom v i) ∧ (h F (hom v i) = 0 ↔ i ∈ F.1) :=
    fun F i => by rw [he]; exact hf F i
  have hbase : ∀ F i, cf (b F) (a F) ⬝ᵥ cx v i = 0 ↔ i ∈ F.1 := by
    intro F i
    rw [cf_cx, ← (hf F i).2]
    exact_mod_cast Iff.rfl
  let S : NI v → ℂ := fun p => cf (b p.1.1) (a p.1.1) ⬝ᵥ cx v p.1.2
  have hS : ∀ f ∈ slackIdeal v, eval S f = 0 :=
    eval_slackIdeal (cx v) (fun F => cf (b F) (a F)) hbase
  have hSr : ∀ f ∈ slackIdeal v, eval (fun p : NI v => (h p.1.1 (hom v p.1.2) : ℂ)) f = 0 := by
    have ee : (fun p : NI v => (h p.1.1 (hom v p.1.2) : ℂ)) = S := by
      funext p
      unfold S
      rw [he, cf_cx]
    rw [ee]; exact hS
  choose d ho hd using splitCoordinate hv hu N h hh A hA hSr
  obtain ⟨g,hg,eg⟩ := factors N A hA d ho hd S (fun p e => p.2 ((hbase _ _).1 e)) hS
  refine ⟨b,a,hf,fun x' a' hx => ?_⟩
  let z : NI v → ℂ := fun p => a' p.1.1 ⬝ᵥ x' p.1.2
  obtain ⟨k,hk,ek⟩ := factors N A hA d ho hd z (fun p e => p.2 ((hx _ _).1 e))
    (eval_slackIdeal x' a' hx)
  refine scaling_equiv (cx v) (fun F => cf (b F) (a F)) x' a'
    (span_cx v (span_of_affine v hv.1)) (cx_separate hv hf)
    (fun i => k (.inl i) / g (.inl i)) (fun F => k (.inr F) / g (.inr F))
    (fun i => div_ne_zero (hk _) (hg _)) (fun F => div_ne_zero (hk _) (hg _)) ?_
  intro F i
  by_cases hi : i ∈ F.1
  · rw [(hx F i).2 hi, (hbase F i).2 hi, mul_zero]
  · let p : NI v := ⟨(F,i),hi⟩
    change z p = k (.inr F) / g (.inr F) * (k (.inl i) / g (.inl i)) * S p
    rw [ek, eg, div_mul_div_comm]
    exact (div_mul_cancel₀ _ (mul_ne_zero (hg (.inr F)) (hg (.inl i)))).symm

/- Containing facets determine a vertex. -/
private theorem vertexByFacets (hv : IsPolytope v) (i j : ι)
    (hij : ∀ F : Fct v, i ∈ F.1 → j ∈ F.1) : i = j := by
  classical
  choose q hn hz using fun F : Fct v => (face_iff v _).1 F.2.1
  have G : Good (fun F : Fct v => F.1) v q := by
    refine ⟨fun F k => ⟨hn F k, ?_⟩, Set.univ, isOpen_univ, convex_univ,
      fun _ => trivial, fun y _ hy => facets_cut v (span_of_affine v hv.1) q hn hz y hy⟩
    change q F (1, v k) = 0 ↔ k ∈ F.1
    conv_rhs => rw [hz F]
    rfl
  have he := (G.face {i} ⟨i,rfl⟩).1 (face_vertex v hv.2 i)
  have hji : j ∈ ({i} : Set ι) := by
    rw [he]
    exact fun F hF => hij F (hF (Set.mem_singleton i))
  exact (Set.mem_singleton_iff.mp hji).symm

/- At t = 1 the six by six determinants vanish, so the row basis has
   at most five members. Restriction to this basis is injective on vertices. -/
private theorem binaryBound (hv : IsPolytope v) (hT : IsToric (slackIdeal v)) :
    Fintype.card ι ≤ 32 := by
  classical
  obtain ⟨n,A,hker⟩ := hT
  let m : Fct v → ι → ℝ := fun F i => if i ∈ F.1 then 0 else 1
  have hmin (r : Fin 6 → Fct v) (c : Fin 6 → ι) :
      (Matrix.of fun j l => m (r j) (c l)).det = 0 := by
    refine zeroMinors m (fun F i hi => by simp [m, hi]) ?_ r c
    intro f hf
    rw [hker] at hf
    have h : tw A (fun _ => 1) f = 0 := hf
    have e : (fun p : NI v => (m p.1.1 p.1.2 : ℂ)) = fun _ => 1 := by
      funext p
      simp [m, p.2]
    rw [e]
    exact allOnes A f h
  obtain ⟨κ, b, _, hs, hl⟩ := exists_linearIndependent' ℝ m
  have hκ : Finite κ := hl.finite
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ ≤ 5 := by
    by_contra! h
    have h6 : 6 ≤ Fintype.card κ := h
    let e : Fin 6 → κ := (Fintype.equivFin κ).symm ∘ Fin.castLE h6
    have hei : Function.Injective e :=
      (Fintype.equivFin κ).symm.injective.comp (Fin.castLE_injective h6)
    obtain ⟨c, hc⟩ := selectMinor _ (hl.comp e hei)
    apply hc
    let D : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun j l => m (b (e j)) (c l)
    change D.transpose.det = 0
    rw [Matrix.det_transpose]
    exact hmin (b ∘ e) c
  let code : ι → κ → Fin 2 := fun i k => if i ∈ (b k).1 then 0 else 1
  have hinj : Function.Injective code := by
    intro i j he
    have readBit (u : ι) (k : κ) : m (b k) u = ((code u k).val : ℝ) := by
      by_cases hu : u ∈ (b k).1 <;> simp [code, m, hu]
    have hb (k : κ) : m (b k) i = m (b k) j := by
      rw [readBit, readBit, he]
    apply vertexByFacets hv i j
    intro F hi
    have hf : m F ∈ Submodule.span ℝ (Set.range (m ∘ b)) := by
      rw [hs]; exact Submodule.subset_span ⟨F, rfl⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
    have heq : m F i = m F j := by
      rw [← ha]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, hb]
    by_contra hj
    simp [m, hi, hj] at heq
  have hle := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_fun, Fintype.card_fin] at hle
  exact hle.trans (show 2 ^ Fintype.card κ ≤ 2 ^ 5 from Nat.pow_le_pow_right (by omega) hcard)

open PT4.Red PT4.Arith PT4.Acn PT4.PapForm

/-- A 4-polytope with a toric slack ideal has at most 32 vertices. -/
theorem toric_vertices_le {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : IsPolytope v)
    (hT : IsToric (slackIdeal v)) : Fintype.card ι ≤ 32 := binaryBound hv hT

/-- **Proposition 12.9 (b)** as printed: for each `t ≥ 1` the slack ideal of `P(t,t)` is not toric. -/
theorem prop_slack_not_printed (t : ℕ) (_ht : 1 ≤ t) (P : NmP t t → Fin 4 → ℝ) (hP : IsPab t t P) :
    ¬ IsToric (slackIdeal P) := by
  intro hT
  obtain ⟨⟨hv,_,_⟩,⟨hcard,_⟩,_⟩ := (printed_Pab t t).2 P hP
  have hN : Nat.card (NmP t t) = 6 * t ^ 2 + 186 * t + 1201 := by rw [hcard]; ring
  let : Finite (NmP t t) := Nat.finite_of_card_ne_zero (by rw [hN]; omega)
  let := Fintype.ofFinite (NmP t t)
  have h := toric_vertices_le hv hT
  rw [← Nat.card_eq_fintype_card, hN] at h
  omega

/-- **Proposition 12.9 (b)** for `t ≥ 193`, the form of `UniquePolytopes.prop_slack_not`. -/
theorem prop_slack_not_short (t : ℕ) (ht : 193 ≤ t) (P : NmP t t → Fin 4 → ℝ) (hP : IsPab t t P) : ¬ IsToric (slackIdeal P) :=
  prop_slack_not_printed t (by omega) P hP

end
end ShortProofs.Slack

/-! Lean checks here that this is the statement of the theorem of `Statements.lean`, word for word. -/

example : type_of% @UniquePolytopes.prop_slack_toric := @ShortProofs.Slack.prop_slack_toric_short

example : type_of% @UniquePolytopes.prop_slack_not := @ShortProofs.Slack.prop_slack_not_short
