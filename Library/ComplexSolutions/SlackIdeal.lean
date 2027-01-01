/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ComplexSolutions.DimensionGap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the step "if the slack ideal contains the toric ideal of the non-incidence graph, then the flag inequality holds" in Section 12 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" (used for Proposition 12.9). Proposition 12.9 itself is not stated in this file.

Objects. Let v be a family of points of R^d with labels i. A facet F is a face whose vectors (1, v_i), i in F, span a space of dimension d. For each pair (F, i) with i not in F there is a variable x_(F,i). The symbolic slack matrix has the rows F, the columns i, the entry x_(F,i) if i is not in F and 0 if i is in F. The slack ideal consists of the complex polynomials f such that p^k f is in the ideal of the (d+2)-minors for some k, where p is the product of all variables. The graph ideal T is the kernel of the map x_(F,i) -> c_i r_F into the polynomial ring in the variables c_i, r_F.

eval_slackIdeal. Let x'_i be complex vectors and a'_F complex forms of length d + 1 with a'_F . x'_i = 0 exactly if i is in F. Let z be the point with the coordinates z_(F,i) = a'_F . x'_i. A (d+2)-minor of the slack matrix, evaluated at z, is the determinant of a product of a (d+2) x (d+1) matrix and a (d+1) x (d+2) matrix. This product has rank at most d + 1, so the determinant is 0. So all elements of the ideal of the minors are 0 at z. If p^k f is in this ideal, then p(z)^k f(z) = 0, and p(z) is not 0, because z has no zero coordinate. So f(z) = 0.

graph_walk, graph_factor, graph_point. Let G be a connected graph on the labels and the facets, in which each edge joins some i to some F with i not in F. Let z be a zero of T without zero coordinates, and fix a label i0. Along a path of G from i0 one finds, for each node, two monomials A, B in the variables x with the following property: the images satisfy B c_i = A c_(i0) for a label node i, and B r_F c_(i0) = A for a facet node F. At the start A = B = 1; at a step along the edge of x_p one replaces (A, B) by (x_p B, A). Put c_i = A(z)/B(z) and r_F = A(z)/B(z). For a pair p = (F, i) the polynomial x_p B_i B_F - A_F A_i has the image 0, since this image times c_(i0) is 0 in a domain. So it is in T, and it vanishes at z. This gives z_p = r_F c_i with all factors not 0.

scaling_equiv. Let the vectors x_i span C^(d+1), let the forms a_F have only the common zero 0, and let a'_F . x'_i = r_F c_i (a_F . x_i) with non-zero factors. Choose a basis x_(j) among the x_i. The vectors x'_(j)/c_j are linearly independent: a relation among them is, after applying a'_F and dividing by r_F, a relation among the x_(j) that all a_F see as 0. Let g be the linear bijection with g(x_(j)) = x'_(j)/c_j. Then a'_F(g y) = r_F a_F(y) on the basis, so for all y. For each i all a_F are 0 at g^(-1)(x'_i - c_i g(x_i)), so x'_i = c_i g(x_i). So the two systems are equivalent.

cx_separate. The facet forms of a polytope have only the common zero 0 over R (forms_separate). Applied to the real part and to the imaginary part of a complex vector this holds over C.

complexUnique_of_graph. Let v be a polytope with a connected graph G as above, and let T be contained in the slack ideal. Let (x', a') be a complex system with a'_F . x'_i = 0 exactly for the incident pairs. By eval_slackIdeal its values are a zero of T without zero coordinates, and so are the values of the vertices and facet forms of v. By graph_point both have the form r_F c_i. So the values differ by non-zero row factors and column factors, and scaling_equiv shows that (x', a') is equivalent to the system of v.

flag_of_graph. Let v be a 4-polytope that is not a pyramid. By exists_norm it has a spanning tree in the graph of the non-incident pairs, which is a connected graph as needed. So v is unique over C among the systems with exactly its incidences, and hence isolated over C (ComplexUnique.isolated). The flag inequality for isolated polytopes that are not pyramids (flag_inequality) gives the claim.

=== STATEMENTS
* eval_slackIdeal : Let v be a finite family of points of R^d with labels i (no polytope hypothesis), and let the facets F of v be the faces for which the vectors (1, v_i), i in F, span a space of dimension d. Let x'_i in C^(d+1) for each label and a'_F in C^(d+1) for each facet, with a'_F . x'_i = 0 if and only if i is in F, for all F and i. Then for every polynomial f in the slack ideal of v (over C, in the variables x_(F,i) for the pairs with i not in F; the saturation of the ideal of the (d+2)-minors of the symbolic slack matrix by the product of all variables) the value of f at x_(F,i) = a'_F . x'_i is 0. The pairing is the bilinear one, without complex conjugation.
  Reader verdict: FAITHFUL
* flag_of_graph : Let v be a 4-polytope with a finite set of labelled vertices (points of R^4 that span R^4 affinely and are convexly independent), such that no facet contains all vertices but one. Suppose that the slack ideal of v contains the kernel of the map x_(F,i) -> c_i r_F, i not in F, from the complex polynomial ring in the variables x_(F,i) to the complex polynomial ring in the variables c_i, r_F. Then 4 (f0 + f3) <= f03 + 24, where f0 is the number of vertices, f3 the number of facets and f03 the number of pairs (F, i) with i in F.
  Reader verdict: FAITHFUL
-/

/-! # The slack ideals of the polytopes P(t,t) are not graphic

SOURCE. Section 12 of the paper, "Slack ideals" (label prop:slack). Definitions: J. Gouveia, A. Macchia, R. R. Thomas, A. Wiebe, Projectively unique polytopes and toric slack ideals
(arXiv 1808.01692v2; J. Pure Appl. Algebra 2020): slack ideal, section 2 (2); toric ideal, section 3; T_P, Definition 3.2; graphic, Definition 4.3.

HAND PROOF. (1) `eval_slackIdeal`: if complex vectors x'_i and forms a'_F in dimension d+1 have a'_F(x'_i) = 0 exactly on the incident pairs, the matrix of the other values is a zero of the slack ideal: it is a product through dimension d+1, so its
(d+2)-minors are 0, and no variable is 0 there. (2) `graph_point`: let z be a zero of T_P without a zero coordinate, and let the graph of the non-incident pairs be connected. Walk from a fixed vertex: for each node there are two monomials A, B whose
images under x_(F,i) -> r_F c_i have the quotient c_i / c_0 or r_F c_0. Put c_i = A(z)/B(z) and r_F = A(z)/B(z). For each edge x_e B_i B_F - A_i A_F is in T_P, so z_e = r_F c_i. (3) `scaling_equiv`: if a'_F(x'_i) = r_F c_i a_F(x_i) with nonzero
factors, the two systems are equivalent. (4) So if T_P is contained in the slack ideal, each complex system with exactly the incidences of P is equivalent to P (`complexUnique_of_graph`), so P is isolated over C, and the flag inequality
gives 4(f0 + f3) - f03 <= 24. For P(t,t) with t >= 193 this is false. The claim "not toric" is in Library.ComplexSolutions.NotToric.
FIDELITY. `slackIdeal`: the saturation of the ideal of the (d+2)-minors of the symbolic slack matrix (rows are facets here, vertices in the source; the minors are the same) by the product of all variables, over C. `graphIdeal`: the kernel of
x_(F,i) -> c_i r_F, into the polynomial ring, which lies in the Laurent ring of the source, so the kernel is the same. `IsToric`: the kernel of a map x_j -> t^(A_j) into a Laurent polynomial ring. No cited hypothesis.
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open MvPolynomial Module PL.U3

open PT4Fin PT4FlagC PT4FlagP

open PU6 (IsPolytope ProjectivelyUnique)

namespace PL.F2

section slack

variable {ι : Type} {d : ℕ}

/-- the non-incident pairs (facet, vertex): the variables of the slack ideal -/
abbrev NI (v : ι → Fin d → ℝ) : Type := {p : Fct v × ι // p.2 ∉ p.1.1}

open Classical in
/-- the symbolic slack matrix -/
noncomputable def symSlack (v : ι → Fin d → ℝ) : Matrix (Fct v) ι (MvPolynomial (NI v) ℂ) := fun F i => if h : i ∉ F.1 then X ⟨(F, i), h⟩ else 0

/-- the ideal of the (d+2)-minors of the symbolic slack matrix -/
noncomputable def minorIdeal (v : ι → Fin d → ℝ) : Ideal (MvPolynomial (NI v) ℂ) :=
  Ideal.span {f | ∃ (r : Fin (d + 2) → Fct v) (c : Fin (d + 2) → ι), f = ((symSlack v).submatrix r c).det}

/-- **the slack ideal**: the saturation by the product of all variables -/
noncomputable def slackIdeal (v : ι → Fin d → ℝ) : Ideal (MvPolynomial (NI v) ℂ) where
  carrier := {f | ∃ k : ℕ, (∏ᶠ p : NI v, (X p : MvPolynomial (NI v) ℂ)) ^ k * f ∈ minorIdeal v}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have h1 := (minorIdeal v).mul_mem_left ((∏ᶠ p : NI v, (X p : MvPolynomial (NI v) ℂ)) ^ l) hk
    have h2 := (minorIdeal v).mul_mem_left ((∏ᶠ p : NI v, (X p : MvPolynomial (NI v) ℂ)) ^ k) hl
    convert (minorIdeal v).add_mem h1 h2 using 1
    ring
  smul_mem' := by
    rintro c f ⟨k, hk⟩
    refine ⟨k, ?_⟩
    convert (minorIdeal v).mul_mem_left c hk using 1
    rw [smul_eq_mul]; ring

/-- the parametrization x_(F,i) -> c_i r_F -/
noncomputable def graphMap (v : ι → Fin d → ℝ) : MvPolynomial (NI v) ℂ →ₐ[ℂ] MvPolynomial (ι ⊕ Fct v) ℂ :=
  aeval fun p => X (.inl p.1.2) * X (.inr p.1.1)

/-- **the toric ideal T_P of the non-incidence graph** -/
noncomputable def graphIdeal (v : ι → Fin d → ℝ) : Ideal (MvPolynomial (NI v) ℂ) := RingHom.ker (graphMap v)

/-- a toric ideal: the kernel of a map x_j -> t^(A_j) into a Laurent polynomial ring -/
def IsToric {σ : Type} (I : Ideal (MvPolynomial σ ℂ)) : Prop :=
  ∃ (n : ℕ) (A : σ → Fin n → ℤ), I = RingHom.ker (aeval fun j => (AddMonoidAlgebra.single (A j) 1 : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    MvPolynomial σ ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ))

variable {v : ι → Fin d → ℝ}

theorem eval_slackIdeal [Finite ι] (x' : ι → Fin (d + 1) → ℂ) (a' : Fct v → Fin (d + 1) → ℂ) (h : ∀ F i, a' F ⬝ᵥ x' i = 0 ↔ i ∈ F.1)
    (f : MvPolynomial (NI v) ℂ) (hf : f ∈ slackIdeal v) : eval (fun p : NI v => a' p.1.1 ⬝ᵥ x' p.1.2) f = 0 := by
  classical
  have := Fintype.ofFinite (NI v)
  set z : NI v → ℂ := fun p => a' p.1.1 ⬝ᵥ x' p.1.2 with hz
  obtain ⟨k, hk⟩ := hf
  have h1 : minorIdeal v ≤ RingHom.ker (eval z) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨r, c, rfl⟩
    show eval z _ = 0
    rw [RingHom.map_det]
    have e : (eval z).mapMatrix ((symSlack v).submatrix r c) = (Matrix.of fun j => a' (r j)) * (Matrix.of fun j => x' (c j)).transpose := by
      ext j l
      rw [Matrix.mul_apply]
      show eval z (symSlack v (r j) (c l)) = a' (r j) ⬝ᵥ x' (c l)
      unfold symSlack
      split_ifs with h2
      · rw [map_zero, (h _ _).2 h2]
      · rw [eval_X]
    rw [e]
    by_contra hd
    have h3 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
    have h4 := (Matrix.rank_mul_le_left (Matrix.of fun j => a' (r j)) (Matrix.of fun j => x' (c j)).transpose).trans (Matrix.rank_le_width _)
    rw [h3, Fintype.card_fin] at h4
    omega
  have h2 : eval z _ = 0 := h1 hk
  rw [map_mul, map_pow, finprod_eq_prod_of_fintype, map_prod] at h2
  refine (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun p _ => ?_))
  rw [eval_X]
  exact fun h0 => p.2 ((h _ _).1 h0)

theorem alg1 {R : Type} [CommRing R] {a b xi xf x0 : R} (h : b * xi = a * x0) : a * xf * x0 = xi * xf * b := by linear_combination (-xf) * h

theorem alg2 {R : Type} [CommRing R] {a b xi xf x0 : R} (h : b * xf * x0 = a) : a * xi = xi * xf * b * x0 := by linear_combination (-xi) * h

theorem alg3 {R : Type} [CommRing R] {ai bi af bf xi xf x0 : R} (q1 : bi * xi = ai * x0) (q2 : bf * xf * x0 = af) :
    (xi * xf * bi * bf - af * ai) * x0 = 0 := by linear_combination (bf * xf * x0) * q1 + (ai * x0) * q2

/-- the walk: for each node two monomials whose images have the quotient c_i / c_0 or r_F c_0 -/
theorem graph_walk {N V W S R : Type} [CommRing S] [CommRing R] (φ : S →+* R) (ε : S →+* ℂ) (x : N → S) (nd : N → V × W) (cc : V → R) (rr : W → R)
    (hφ : ∀ p, φ (x p) = cc (nd p).1 * rr (nd p).2) (hz : ∀ p, ε (x p) ≠ 0) (G : SimpleGraph (V ⊕ W))
    (hbip : ∀ u w, G.Adj u w → ∃ p, (u = .inl (nd p).1 ∧ w = .inr (nd p).2) ∨ (w = .inl (nd p).1 ∧ u = .inr (nd p).2)) (i₀ : V)
    (u : V ⊕ W) (hu : Relation.ReflTransGen G.Adj (.inl i₀) u) :
    ∃ A B : S, ε A ≠ 0 ∧ ε B ≠ 0 ∧ (∀ i, u = .inl i → φ B * cc i = φ A * cc i₀) ∧ ∀ F, u = .inr F → φ B * rr F * cc i₀ = φ A := by
  induction hu with
  | refl => exact ⟨1, 1, by simp, by simp, fun i h => by rw [Sum.inl.inj h], fun F h => by cases h⟩
  | tail _ hadj ih =>
    obtain ⟨A, B, hA, hB, h1, h2⟩ := ih
    obtain ⟨p, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hbip _ _ hadj
    · refine ⟨x p * B, A, by rw [map_mul]; exact mul_ne_zero (hz _) hB, hA, fun i h => ?_, fun F h => ?_⟩
      · rw [e2] at h; cases h
      · rw [e2] at h
        rw [← Sum.inr.inj h, map_mul, hφ]
        exact alg1 (h1 _ e1)
    · refine ⟨x p * B, A, by rw [map_mul]; exact mul_ne_zero (hz _) hB, hA, fun i h => ?_, fun F h => ?_⟩
      · rw [e1] at h
        rw [← Sum.inl.inj h, map_mul, hφ]
        exact alg2 (h2 _ e2)
      · rw [e1] at h; cases h

/-- the factors, from the walk: if all elements of the kernel of φ are zeros of ε, then ε (x_p) = r_F c_i -/
theorem graph_factor {N V W S R : Type} [CommRing S] [CommRing R] [IsDomain R] (φ : S →+* R) (ε : S →+* ℂ) (x : N → S) (nd : N → V × W) (cc : V → R)
    (rr : W → R) (hφ : ∀ p, φ (x p) = cc (nd p).1 * rr (nd p).2) (hz : ∀ p, ε (x p) ≠ 0) (G : SimpleGraph (V ⊕ W)) (hG : G.Connected)
    (hbip : ∀ u w, G.Adj u w → ∃ p, (u = .inl (nd p).1 ∧ w = .inr (nd p).2) ∨ (w = .inl (nd p).1 ∧ u = .inr (nd p).2)) (i₀ : V) (h0 : cc i₀ ≠ 0)
    (h : ∀ f, φ f = 0 → ε f = 0) :
    ∃ (c : V → ℂ) (r : W → ℂ), (∀ i, c i ≠ 0) ∧ (∀ F, r F ≠ 0) ∧ ∀ p, ε (x p) = r (nd p).2 * c (nd p).1 := by
  choose A B hA hB h1 h2 using fun u => graph_walk φ ε x nd cc rr hφ hz G hbip i₀ u ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (hG.preconnected _ u))
  refine ⟨fun i => ε (A (.inl i)) / ε (B (.inl i)), fun F => ε (A (.inr F)) / ε (B (.inr F)),
    fun i => div_ne_zero (hA _) (hB _), fun F => div_ne_zero (hA _) (hB _), fun p => ?_⟩
  have q1 := h1 (.inl (nd p).1) _ rfl
  have q2 := h2 (.inr (nd p).2) _ rfl
  have h3 := h (x p * B (.inl (nd p).1) * B (.inr (nd p).2) - A (.inr (nd p).2) * A (.inl (nd p).1)) (by
    rw [map_sub, map_mul, map_mul, map_mul, hφ]
    exact (mul_eq_zero.1 (alg3 q1 q2)).resolve_right h0)
  rw [map_sub, map_mul, map_mul, map_mul] at h3
  have h4 := hB (.inl (nd p).1)
  have h5 := hB (.inr (nd p).2)
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h5 h4)]
  linear_combination h3

/-- a zero of T_P without zero coordinates has the form r_F c_i -/
theorem graph_point (G : SimpleGraph (ι ⊕ Fct v)) (hG : G.Connected)
    (hbip : ∀ u w, G.Adj u w → ∃ i F, ((u = .inl i ∧ w = .inr F) ∨ (w = .inl i ∧ u = .inr F)) ∧ i ∉ F.1) (i₀ : ι)
    (z : NI v → ℂ) (hz : ∀ p, z p ≠ 0) (h : ∀ f ∈ graphIdeal v, eval z f = 0) :
    ∃ (c : ι → ℂ) (r : Fct v → ℂ), (∀ i, c i ≠ 0) ∧ (∀ F, r F ≠ 0) ∧ ∀ p : NI v, z p = r p.1.1 * c p.1.2 := by
  obtain ⟨c, r, hc, hr, h1⟩ := graph_factor (graphMap v : MvPolynomial (NI v) ℂ →ₐ[ℂ] MvPolynomial (ι ⊕ Fct v) ℂ).toRingHom (eval z)
    (fun p : NI v => X p) (fun p => (p.1.2, p.1.1)) (fun i => X (.inl i)) (fun F => X (.inr F)) (fun p => aeval_X _ _) (fun p => by rw [eval_X]; exact hz p)
    G hG (fun u w hadj => by
      obtain ⟨i, F, h1, hi⟩ := hbip u w hadj
      exact ⟨⟨(F, i), hi⟩, h1⟩) i₀ (X_ne_zero _) (fun f hf => h f hf)
  exact ⟨c, r, hc, hr, fun p => by rw [← h1 p, eval_X]⟩

/-- systems whose values differ by nonzero row and column factors are equivalent -/
theorem scaling_equiv {Φ : Type} (x : ι → Fin (d + 1) → ℂ) (a : Φ → Fin (d + 1) → ℂ) (x' : ι → Fin (d + 1) → ℂ) (a' : Φ → Fin (d + 1) → ℂ)
    (hs : Submodule.span ℂ (Set.range x) = ⊤) (ha : ∀ y, (∀ F, a F ⬝ᵥ y = 0) → y = 0) (c : ι → ℂ) (r : Φ → ℂ) (hc : ∀ i, c i ≠ 0) (hr : ∀ F, r F ≠ 0)
    (h : ∀ F i, a' F ⬝ᵥ x' i = r F * c i * (a F ⬝ᵥ x i)) : Equivalent x a x' a' := by
  classical
  obtain ⟨κ, b0, hb0i, hb0s, hb0l⟩ := exists_linearIndependent' ℂ x
  have hκ : Finite κ := hb0l.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hκc : Fintype.card κ = d + 1 := by
    have h1 := finrank_span_eq_card hb0l
    rw [hb0s, hs, finrank_top, Module.finrank_fin_fun] at h1
    exact h1.symm
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  let x2 : κ → Fin (d + 1) → ℂ := fun j => (c (b0 j))⁻¹ • x' (b0 j)
  have hx2 : ∀ F j, a' F ⬝ᵥ x2 j = r F * (a F ⬝ᵥ x (b0 j)) := fun F j => by
    show a' F ⬝ᵥ ((c (b0 j))⁻¹ • x' (b0 j)) = _
    rw [dotProduct_smul, h, smul_eq_mul]
    have := hc (b0 j)
    field_simp
  have hli : LinearIndependent ℂ x2 := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    refine Fintype.linearIndependent_iff.1 hb0l t (ha _ fun F => ?_)
    have h1 := congrArg (fun y => a' F ⬝ᵥ y) ht
    simp only [dotProduct_sum, dotProduct_smul, hx2, dotProduct_zero, smul_eq_mul] at h1
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, Function.comp_apply]
    refine (mul_eq_zero.1 (?_ : r F * _ = 0)).resolve_left (hr F)
    rw [Finset.mul_sum, ← h1]
    exact Finset.sum_congr rfl fun j _ => by ring
  let β := basisOfLinearIndependentOfCardEqFinrank hb0l (by rw [hκc, Module.finrank_fin_fun])
  let β' := basisOfLinearIndependentOfCardEqFinrank hli (by rw [hκc, Module.finrank_fin_fun])
  let g := β.equiv β' (Equiv.refl κ)
  have hg : ∀ j, g (x (b0 j)) = x2 j := fun j => by
    have h1 : β j = x (b0 j) := by simp [β]
    have h2 : β' j = x2 j := by simp [β']
    rw [← h1, ← h2]
    simp [g]
  have hd : ∀ F y, a' F ⬝ᵥ g y = r F * (a F ⬝ᵥ y) := by
    intro F y
    have hy : y ∈ Submodule.span ℂ (Set.range (x ∘ b0)) := by rw [hb0s, hs]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; show a' F ⬝ᵥ g (x (b0 j)) = _; rw [hg, hx2]; rfl
    | zero => simp
    | add y z _ _ h1 h2 => rw [map_add, dotProduct_add, h1, h2, dotProduct_add, mul_add]
    | smul t y _ h1 => rw [map_smul, dotProduct_smul, h1, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  refine ⟨g, c, r, fun i => ⟨hc i, ?_⟩, fun F => ⟨hr F, hd F⟩⟩
  have h1 : g.symm (x' i - c i • g (x i)) = 0 := ha _ fun F => by
    have h2 := hd F (g.symm (x' i - c i • g (x i)))
    rw [LinearEquiv.apply_symm_apply, dotProduct_sub, dotProduct_smul, hd, h, smul_eq_mul] at h2
    exact (mul_eq_zero.1 (h2.symm.trans (by ring))).resolve_left (hr F)
  rw [LinearEquiv.map_eq_zero_iff] at h1
  exact sub_eq_zero.1 h1

/-- the complex facet forms separate the complex vectors -/
theorem cx_separate [Fintype ι] (hv : IsPolytope v) {b : Fct v → ℝ} {a : Fct v → Fin d → ℝ} (hf : FacetForms v b a) (y : Fin (d + 1) → ℂ)
    (hy : ∀ F, cf (b F) (a F) ⬝ᵥ y = 0) : y = 0 := by
  have hs := span_of_affine v hv.1
  have h2 : ∀ F : Fct v, F.1 = {i | lin (b F, a F) (1, v i) = 0} := fun F => by
    ext i
    rw [← (hf F i).2]
    simp [lin_apply]
  have e : ∀ F, b F * (y 0) + ∑ k, a F k * y k.succ = 0 := fun F => by
    have := hy F
    simpa [cf, dotProduct, Fin.sum_univ_succ] using this
  have r1 := forms_separate v hs _ h2 ((y 0).re, fun k => (y k.succ).re) fun F => by
    have := congrArg Complex.re (e F)
    simpa [lin_apply] using this
  have r2 := forms_separate v hs _ h2 ((y 0).im, fun k => (y k.succ).im) fun F => by
    have := congrArg Complex.im (e F)
    simpa [lin_apply] using this
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · exact Complex.ext (congrArg Prod.fst r1) (congrArg Prod.fst r2)
  · exact Complex.ext (congrFun (congrArg Prod.snd r1) k) (congrFun (congrArg Prod.snd r2) k)

/-- if T_P is contained in the slack ideal, each complex system with exactly the incidences of P is equivalent to P -/
theorem complexUnique_of_graph [Fintype ι] (hv : IsPolytope v) (G : SimpleGraph (ι ⊕ Fct v)) (hG : G.Connected)
    (hbip : ∀ u w, G.Adj u w → ∃ i F, ((u = .inl i ∧ w = .inr F) ∨ (w = .inl i ∧ u = .inr F)) ∧ i ∉ F.1) (i₀ : ι)
    (hI : graphIdeal v ≤ slackIdeal v) : ComplexUnique v := by
  obtain ⟨b, a, hf⟩ := exists_forms v
  refine ⟨b, a, hf, fun x' a' h => ?_⟩
  have hv0 : ∀ F i, cf (b F) (a F) ⬝ᵥ cx v i = 0 ↔ i ∈ F.1 := fun F i => by
    rw [cf_cx, ← (hf F i).2]; exact_mod_cast Iff.rfl
  obtain ⟨c, r, hc, hr, h1⟩ := graph_point G hG hbip i₀ _ (fun p h0 => p.2 ((h _ _).1 h0)) fun f hf => eval_slackIdeal x' a' h f (hI hf)
  obtain ⟨c0, r0, hc0, hr0, h2⟩ := graph_point G hG hbip i₀ _ (fun p h0 => p.2 ((hv0 _ _).1 h0)) fun f hf => eval_slackIdeal _ _ hv0 f (hI hf)
  refine scaling_equiv _ _ x' a' (span_cx v (span_of_affine v hv.1)) (cx_separate hv hf) (fun i => c i / c0 i) (fun F => r F / r0 F)
    (fun i => div_ne_zero (hc i) (hc0 i)) (fun F => div_ne_zero (hr F) (hr0 F)) fun F i => ?_
  by_cases hi : i ∈ F.1
  · rw [(h F i).2 hi, (hv0 F i).2 hi, mul_zero]
  · have e1 := h1 ⟨(F, i), hi⟩
    have e2 := h2 ⟨(F, i), hi⟩
    simp only at e1 e2
    rw [e1, e2]
    have := hc0 i
    have := hr0 F
    field_simp

end slack

/-- **A graphic slack ideal forces the flag inequality.** Let v be a 4-polytope that is not a pyramid. If its slack ideal contains the toric ideal of the non-incidence graph, then 4 (f0 + f3) - f03 <= 24. -/
theorem flag_of_graph {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hnp : ¬ IsPyramid v) (hI : graphIdeal v ≤ slackIdeal v) :
    4 * (Fintype.card ι + Nat.card (Fct v)) ≤ Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} + 24 := by
  obtain ⟨B, T, hN⟩ := exists_norm v hv hnp
  exact flag_inequality v hv hnp (complexUnique_of_graph hv T hN.tree.connected hN.edge (B 0) hI).isolated

end PL.F2
