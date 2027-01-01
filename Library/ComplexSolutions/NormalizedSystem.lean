/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ComplexSolutions.LocalDimension
public import Library.ComplexSolutions.NearPoint

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 12.8, the choice and parts (a) and (b), "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

OBJECTS. Let v : I -> R^d be a family of points. FacetForms v b a means: for each facet F the numbers b_F and a_F satisfy b_F + a_F . v_i >= 0 for all i, with equality exactly for i in F. The unknowns are d+1 coordinates x_i for each name i and d+1 coordinates a_F for each facet F. The base point has x_i = (1, v_i) and a_F = (b_F, a_F). IsNorm v B T means: B is a choice of d+1 names whose vectors (1, v_(B j)) are linearly independent over R, and T is a tree on the disjoint union of the names and the facets, each edge of which joins a name i and a facet F with i not in F. The normalized system sys consists of the equations a_F . x_i = 0 for each i in F; x_(B j) = (1, v_(B j)) for each j, coordinate by coordinate; and a_F . x_i = (value at the base point) for each edge {i, F} of T.

sys_zero. At the base point the first equations hold because b_F + a_F . v_i = 0 for i in F, and the others hold because they are normalized by the values at the base point.

dim_bound. Count the unknowns and equations. There are (d+1)(f_0 + f) unknowns, where f_0 is the number of names and f the number of facets (card_vars). There are (number of incidences) + (d+1)^2 + (f_0 + f - 1) equations, because a tree on f_0 + f points has f_0 + f - 1 edges (card_eqs). By Krull's height theorem the local ring at the base point of the quotient by an ideal with e generators that vanish there has dimension at least (number of unknowns) - e (locDim_ge). The hypothesis on n says exactly that n is at most this difference.

one_real_point. The set U is given by finitely many strict inequalities near the base point: a_F . x_i > 0 for all pairs with i not in F, together with the open condition that the points x_i give vectors near the vectors (1, v_i). Let z in U be a real solution. The points x_i, scaled to have first coordinate 1, form a polytope with the same faces as v (near_unique uses that the faces are determined by the signs at the facet forms), so projective uniqueness gives a linear isomorphism g and positive factors with x_i = k_i g(1, v_i) and a_F = m_F (g inverse transposed)(b_F, a_F). The tree equations give k_i m_F = 1 for each edge of T. As T is connected, all k_i are equal to one number k and all m_F are 1/k. The equations at the names B j say that k g fixes d+1 independent vectors, so k g = 1, x_i = (1, v_i) and a_F = (b_F, a_F).

exists_forms. A facet is a face, and by definition a face is the zero set of an affine inequality that is valid for all points. Choose one for each facet.

exists_norm. Here d = 4, the family is finite and it is a polytope that is not a pyramid. Join a name i and a facet F if i is not in F. This graph is connected (connected_of_not_pyramid). Suppose that it is not. No facet contains all names, and no name is in all facets, so each connected part contains names and facets. Let I1 be the names of one part and I2 the other names. Then each facet contains all names of I1 or all names of I2. Let U1 and U2 be the spans of the vectors (1, v_i) with i in I1 and in I2. Each facet form is 0 on U1 or on U2, so all facet forms are 0 on the intersection of U1 and U2, and this intersection is 0, because the facet forms of a polytope have only the common zero 0. As U1 + U2 is the whole space of dimension 5, one of the two, say U1, has dimension 1 or 2. So the points v_i with i in I1 are one point or the two ends of a segment. Let i be one of these names. There is a linear form that is 1 at (1, v_i), 0 at the other end if there is one, and 0 on U2. It is >= 0 at all names, and it is 0 at all names but i. The other names span a space of dimension 4, so they form a facet, and the polytope is a pyramid, a contradiction. Take a spanning tree T. The vectors (1, v_i) span R x R^4 because the affine span of the points is R^4, so five of them are independent; these are the B j.

=== STATEMENTS
* sys_zero : Let v be a family of points in R^d with facet forms (b, a): b_F + a_F . v_i >= 0 for all i, with equality exactly for i in F. For any B and T, each equation of the normalized system is 0 at the base point (1, v_i), (b_F, a_F), read as a complex point. It is not assumed that v is a polytope.
  Reader verdict: FAITHFUL
* dim_bound : Let v be a finite family in R^d with facet forms (b, a), and B, T a normalization (the vectors (1, v_(B j)), j = 0, ..., d, are independent; T is a tree on names and facets whose edges join i and F with i not in F). If a natural n satisfies n + (number of pairs of a facet and a name in it) + (d+1)^2 <= d (number of names + number of facets) + 1, then n is at most the Krull dimension of the local ring at the base point of the complex polynomial ring modulo the ideal that the equations generate.
  Reader verdict: FAITHFUL
* one_real_point : Let v be a finite family in R^d that is a projectively unique polytope, (b, a) facet forms and B, T a normalization. There is an open set U of the real space of the unknowns that contains the base point such that each z in U that satisfies all equations of the normalized system is the base point.
  Reader verdict: FAITHFUL
* exists_forms : For every family v of points in R^d (no further hypothesis) there are b and a that are facet forms of v.
  Reader verdict: FAITHFUL
* exists_norm : For every finite family v in R^4 that is a polytope and is not a pyramid (no facet contains all names but one) there are five names B and a tree T that form a normalization.
  Reader verdict: FAITHFUL
-/

/-! # The normalized complex system of a polytope: its local dimension, and its one real point

SOURCE. Proposition 12.8 (a) and (b) of the paper (label prop:cxdim).

HAND PROOF. `sys_zero`: the vertices (1, v_i) and the facet forms solve the equations. `card_eqs`: a spanning tree of f0 + f3 nodes has f0 + f3 - 1 edges. `dim_bound`: Krull's bound (`le_locDim`). `one_real_point`: a real solution z near the
base point has a_F(x_i) = 0 on the incident pairs by the equations and a_F(x_i) > 0 on the finitely many other pairs, because this is an open condition. Now use `near_unique`. `exists_norm`: the graph of the non-incident pairs of a 4-polytope that
is not a pyramid is connected (lemma `connected_of_not_pyramid`), so it has a spanning tree; the vertex vectors span.
FIDELITY. `Vars`: d+1 coordinates for each vertex and each facet. `sys`: the incidence equations a_F(x_i) = 0, the equations x_i = (1, v_i) for the d+1 vertices B, and a_F(x_i) = its value at the base point for each edge of T. `IsNorm v B T`: the
vectors of B are independent, T is a spanning tree, and each edge joins a vertex and a facet that does not contain it. A real point is a point with real coordinates. Every dimension d where not said otherwise.
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open MvPolynomial Module Topology

namespace PL.F2

open PT4Fin PT4FlagC PT4FlagP

open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique dual_coord)

/-- Krull's bound, subtracted form -/
theorem locDim_ge {σ κ : Type} [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ ℂ) (p : σ → ℂ) (hp : ∀ k, eval p (f k) = 0) (n : ℕ)
    (hn : n + Fintype.card κ ≤ Fintype.card σ) : (n : WithBot ℕ∞) ≤ LocDim (Ideal.span (Set.range f)) p := by
  have h := le_locDim f p hp
  generalize LocDim (Ideal.span (Set.range f)) p = D at h ⊢
  induction D using WithBot.recBotCoe with
  | bot => rw [WithBot.bot_add] at h; exact absurd h (by exact not_le.2 (WithBot.bot_lt_coe _))
  | coe D =>
    induction D using ENat.recTopCoe with
    | top => exact WithBot.coe_le_coe.2 le_top
    | coe m =>
      have h' : ((Fintype.card σ : ℕ∞) : WithBot ℕ∞) ≤ ((m + Fintype.card κ : ℕ∞) : WithBot ℕ∞) := h
      have h2 : (Fintype.card σ : ℕ∞) ≤ (m : ℕ∞) + Fintype.card κ := WithBot.coe_le_coe.1 h'
      have h3 : Fintype.card σ ≤ m + Fintype.card κ := by exact_mod_cast h2
      have h4 : n ≤ m := by omega
      exact_mod_cast h4

section sys

variable {ι : Type} {d : ℕ}

/-- the coordinates of the vectors of the vertices and of the forms of the facets -/
abbrev Vars (v : ι → Fin d → ℝ) : Type := (ι ⊕ Fct v) × Fin (d + 1)

/-- the base point: the vectors (1, v i) and the forms (b F, a F) -/
noncomputable def base (v : ι → Fin d → ℝ) (b : Fct v → ℝ) (a : Fct v → Fin d → ℝ) : Vars v → ℝ :=
  fun s => Sum.elim (fun i => (Fin.cons 1 (v i) : Fin (d + 1) → ℝ)) (fun F => Fin.cons (b F) (a F)) s.1 s.2

/-- a real point as a complex point -/
def toC {σ : Type} (z : σ → ℝ) : σ → ℂ := fun s => (z s : ℂ)

/-- the names of the equations: incident pairs, coordinates of the d+1 fixed vertices, edges of the tree -/
abbrev Eqs (v : ι → Fin d → ℝ) (T : SimpleGraph (ι ⊕ Fct v)) : Type :=
  {p : Fct v × ι // p.2 ∈ p.1.1} ⊕ ((Fin (d + 1) × Fin (d + 1)) ⊕ T.edgeSet)

/-- the normalized complex system -/
noncomputable def sys (v : ι → Fin d → ℝ) (b : Fct v → ℝ) (a : Fct v → Fin d → ℝ) (B : Fin (d + 1) → ι) (T : SimpleGraph (ι ⊕ Fct v)) :
    Eqs v T → MvPolynomial (Vars v) ℂ :=
  Sum.elim (fun p => val p.1.1 p.1.2) (Sum.elim (fun q => X (.inl (B q.1), q.2) - C (cx v (B q.1) q.2))
    (fun e => edgePoly (cx v) (fun F => cf (b F) (a F)) (Quot.out e.1).1 (Quot.out e.1).2))

/-- a normalization: d+1 independent vertex vectors, and a spanning tree of the graph of the non-incident pairs -/
structure IsNorm (v : ι → Fin d → ℝ) (B : Fin (d + 1) → ι) (T : SimpleGraph (ι ⊕ Fct v)) : Prop where
  indep : LinearIndependent ℝ (hom v ∘ B)
  tree : T.IsTree
  edge : ∀ u w, T.Adj u w → ∃ i F, ((u = .inl i ∧ w = .inr F) ∨ (w = .inl i ∧ u = .inr F)) ∧ i ∉ F.1

variable {v : ι → Fin d → ℝ} {b : Fct v → ℝ} {a : Fct v → Fin d → ℝ} {B : Fin (d + 1) → ι} {T : SimpleGraph (ι ⊕ Fct v)}

theorem toC_base : toC (base v b a) = pt (cx v) (fun F => cf (b F) (a F)) := by
  funext ⟨s, k⟩
  rcases s with i | F <;> refine Fin.cases ?_ (fun k => ?_) k <;> simp [toC, base, pt, cx, cf]

/-- the base point is a solution -/
theorem sys_zero (hf : FacetForms v b a) (k : Eqs v T) : eval (toC (base v b a)) (sys v b a B T k) = 0 := by
  rw [toC_base]
  rcases k with p | q | e
  · simp only [sys, Sum.elim_inl, eval_val, cf_cx]
    exact_mod_cast (hf _ _).2.2 p.2
  · simp [sys, pt]
  · simp only [sys, Sum.elim_inr]
    generalize (Quot.out e.1).1 = u
    generalize (Quot.out e.1).2 = w
    rcases u with i | F <;> rcases w with i' | F' <;> simp [edgePoly, eval_val]

/-- the number of the equations is f0(d-1) + (d+1)^2 + (f0 + f(d-1) - 1), where f0(d-1) is the number of the incident pairs -/
theorem card_eqs [Finite ι] (hT : T.IsTree) :
    Nat.card (Eqs v T) + 1 = Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} + (d + 1) ^ 2 + (Nat.card ι + Nat.card (Fct v)) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite (Fct v)
  have : Fintype T.edgeSet := Fintype.ofFinite _
  have h := hT.card_edgeFinset
  rw [SimpleGraph.edgeFinset_card, Fintype.card_sum] at h
  rw [Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := T.edgeSet), Nat.card_eq_fintype_card (α := Fin (d + 1)), Fintype.card_fin,
    Nat.card_eq_fintype_card (α := ι), Nat.card_eq_fintype_card (α := Fct v), pow_two]
  omega

/-- the number of the variables -/
theorem card_vars [Finite ι] : Nat.card (Vars v) = (d + 1) * (Nat.card ι + Nat.card (Fct v)) := by
  rw [Nat.card_prod, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin (d + 1)), Fintype.card_fin, Nat.mul_comm]

/-- **The local complex dimension at the base point is at least d (f0 + f(d-1)) - f0(d-1) - ((d+1)^2 - 1).** -/
theorem dim_bound [Finite ι] (hf : FacetForms v b a) (hN : IsNorm v B T) (n : ℕ)
    (hn : n + Nat.card {p : Fct v × ι // p.2 ∈ p.1.1} + (d + 1) ^ 2 ≤ d * (Nat.card ι + Nat.card (Fct v)) + 1) :
    (n : WithBot ℕ∞) ≤ LocDim (Ideal.span (Set.range (sys v b a B T))) (toC (base v b a)) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite (Vars v)
  have := Fintype.ofFinite (Eqs v T)
  refine locDim_ge _ _ (sys_zero hf) n ?_
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_vars]
  have h := card_eqs (v := v) hN.tree
  have e : (d + 1) * (Nat.card ι + Nat.card (Fct v)) = d * (Nat.card ι + Nat.card (Fct v)) + (Nat.card ι + Nat.card (Fct v)) := by ring
  omega

/-- the vectors of a real point -/
def vecs (z : Vars v → ℝ) (i : ι) : Eh d := (z (.inl i, 0), fun k => z (.inl i, k.succ))

/-- the forms of a real point -/
noncomputable def forms (z : Vars v → ℝ) (F : Fct v) : Dual ℝ (Eh d) := lin (z (.inr F, 0), fun k => z (.inr F, k.succ))

theorem eval_toC (z : Vars v → ℝ) (F : Fct v) (i : ι) : eval (toC z) (val F i) = ((forms z F (vecs z i) : ℝ) : ℂ) := by
  simp [val, toC, forms, vecs, lin_apply, Fin.sum_univ_succ]

theorem vecs_base (i : ι) : vecs (base v b a) i = hom v i := by
  simp [vecs, base]

theorem forms_base (F : Fct v) (y : Fin d → ℝ) : forms (base v b a) F (1, y) = b F + ∑ k, a F k * y k := by
  simp [forms, base, lin_apply]

/-- **One real point.** If v is projectively unique, then a neighbourhood of the base point contains no other real solution of the normalized system. -/
theorem one_real_point [Fintype ι] (hv : IsPolytope v) (hu : ProjectivelyUnique v) (hf : FacetForms v b a) (hN : IsNorm v B T) :
    ∃ U : Set (Vars v → ℝ), IsOpen U ∧ base v b a ∈ U ∧ ∀ z ∈ U, (∀ k, eval (toC z) (sys v b a B T k) = 0) → z = base v b a := by
  classical
  have hs := span_of_affine v hv.1
  have hι : Nonempty ι := ⟨B 0⟩
  obtain ⟨i₀⟩ := hι
  have hF₀ : Nonempty (Fct v) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    choose h _ h2 using fun F : Fct v => (face_iff v _).1 F.2.1
    have h0 := forms_separate v hs h h2 (hom v i₀) fun F => (hc.false F).elim
    exact one_ne_zero (congrArg Prod.fst h0)
  obtain ⟨F₀⟩ := hF₀
  have hB : Submodule.span ℝ (Set.range (hom v ∘ B)) = ⊤ :=
    hN.indep.span_eq_top_of_card_eq_finrank' (by rw [finrank_Eh, Fintype.card_fin])
  have hh : ∀ F i, 0 ≤ forms (base v b a) F (1, v i) ∧ (forms (base v b a) F (1, v i) = 0 ↔ i ∈ F.1) := fun F i => by
    rw [forms_base]; exact hf F i
  have h1 := near_unique v hv hu (forms (base v b a)) hh T hN.tree.connected hN.edge B hB i₀ F₀
  have hc : Continuous fun z : Vars v → ℝ => vecs z := by
    unfold vecs; fun_prop
  have hb : vecs (base v b a) = hom v := funext vecs_base
  have ht : Filter.Tendsto (fun z : Vars v → ℝ => vecs z) (𝓝 (base v b a)) (𝓝 (hom v)) := by
    have := hc.tendsto (base v b a)
    rwa [hb] at this
  have h2 := ht.eventually h1
  have h3 : ∀ᶠ z in 𝓝 (base v b a), ∀ (F : Fct v) (i : ι), i ∉ F.1 → 0 < forms z F (vecs z i) := by
    have := Fintype.ofFinite (Fct v)
    rw [Filter.eventually_all]
    intro F
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i ∈ F.1
    · exact Filter.Eventually.of_forall fun _ h => absurd hi h
    · have h4 : 0 < forms (base v b a) F (vecs (base v b a) i) := by
        rw [vecs_base]
        exact lt_of_le_of_ne (hh F i).1 fun e => hi ((hh F i).2.1 e.symm)
      have h5 : Continuous fun z : Vars v → ℝ => forms z F (vecs z i) := by
        simp only [forms, vecs, lin_apply]; fun_prop
      exact (h5.continuousAt.eventually (lt_mem_nhds h4)).mono fun z hz _ => hz
  obtain ⟨U, hU, hUo, hUm⟩ := eventually_nhds_iff.1 (h2.and h3)
  refine ⟨U, hUo, hUm, fun z hz hsol => ?_⟩
  obtain ⟨g1, g2⟩ := hU z hz
  have hinc : ∀ F i, i ∈ F.1 → forms z F (vecs z i) = 0 := fun F i hi => by
    have := hsol (.inl ⟨(F, i), hi⟩)
    simp only [sys, Sum.elim_inl, eval_toC] at this
    exact_mod_cast this
  have hbas : ∀ j k, z (.inl (B j), k) = (Fin.cons 1 (v (B j)) : Fin (d + 1) → ℝ) k := fun j k => by
    have := hsol (.inr (.inl (j, k)))
    simp only [sys, Sum.elim_inr, Sum.elim_inl, map_sub, eval_X, eval_C] at this
    have h6 : ((z (.inl (B j), k) : ℝ) : ℂ) = cx v (B j) k := sub_eq_zero.1 this
    have h7 : cx v (B j) k = (((Fin.cons 1 (v (B j)) : Fin (d + 1) → ℝ) k : ℝ) : ℂ) := by
      refine Fin.cases ?_ (fun k => ?_) k <;> simp [cx]
    rw [h7] at h6
    exact_mod_cast h6
  have htree : ∀ i F, T.Adj (.inl i) (.inr F) → forms z F (vecs z i) = forms (base v b a) F (hom v i) := by
    intro i F hadj
    have h1 := hsol (.inr (.inr ⟨s(.inl i, .inr F), hadj⟩))
    have h2 : s((Quot.out s((.inl i : ι ⊕ Fct v), (.inr F : ι ⊕ Fct v))).1, (Quot.out s((.inl i : ι ⊕ Fct v), (.inr F : ι ⊕ Fct v))).2) = s(.inl i, .inr F) :=
      Quot.out_eq _
    have h8 : cf (b F) (a F) ⬝ᵥ cx v i = ((forms (base v b a) F (hom v i) : ℝ) : ℂ) := by rw [cf_cx, ← forms_base]
    rw [Sym2.eq_iff] at h2
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    all_goals
      simp only [sys, Sum.elim_inr, h3, h4, edgePoly, map_sub, eval_toC, eval_C, h8] at h1
      exact_mod_cast sub_eq_zero.1 h1
  obtain ⟨e1, e2⟩ := g1 (forms z) (fun F i => by
    by_cases hi : i ∈ F.1
    · exact ⟨(hinc F i hi).ge, iff_of_true (hinc F i hi) hi⟩
    · exact ⟨(g2 F i hi).le, iff_of_false (g2 F i hi).ne' hi⟩)
    (fun j => Prod.ext (hbas j 0) (funext fun k => hbas j k.succ)) htree
  funext ⟨s, k⟩
  rcases s with i | F
  · have h4 : vecs z i = vecs (base v b a) i := by rw [e1, vecs_base]
    refine Fin.cases ?_ (fun k => ?_) k
    · exact congrArg Prod.fst h4
    · exact congrFun (congrArg Prod.snd h4) k
  · have h4 : forms z F = forms (base v b a) F := by rw [e2]
    refine Fin.cases ?_ (fun k => ?_) k
    · have := LinearMap.congr_fun h4 (1, 0)
      simpa [forms, lin_apply] using this
    · have := LinearMap.congr_fun h4 (0, Pi.single k 1)
      simpa [forms, lin_apply, Pi.single_apply] using this

theorem exists_forms (v : ι → Fin d → ℝ) : ∃ b a, FacetForms v b a := by
  choose b a h1 h2 using fun F : Fct v => F.2.1
  exact ⟨b, a, fun F i => ⟨h1 F i, by conv_rhs => rw [h2 F]
                                      rfl⟩⟩

end sys

/-- a 4-polytope that is not a pyramid has a normalization -/
theorem exists_norm {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hnp : ¬ IsPyramid v) : ∃ B T, IsNorm v B T := by
  classical
  have hs := span_of_affine v hv.1
  let G : SimpleGraph (ι ⊕ Fct v) :=
    { Adj := fun u w => ∃ i F, ((u = .inl i ∧ w = .inr F) ∨ (w = .inl i ∧ u = .inr F)) ∧ i ∉ F.1
      symm := ⟨fun _ _ ⟨i, F, h, h'⟩ => ⟨i, F, h.symm, h'⟩⟩
      loopless := ⟨fun u ⟨i, F, h, _⟩ => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> cases h2⟩ }
  obtain ⟨T, hTG, hT⟩ := (connected_of_not_pyramid v hv hnp G fun i F hi => ⟨i, F, Or.inl ⟨rfl, rfl⟩, hi⟩).exists_isTree_le
  obtain ⟨κ, b0, hb0i, hb0s, hb0l⟩ := exists_linearIndependent' ℝ (hom v)
  have : Fintype κ := Fintype.ofInjective b0 hb0i
  have hκ : Fintype.card κ = 5 := by
    have h1 := finrank_span_eq_card hb0l
    rw [hb0s, hs, finrank_top, finrank_Eh] at h1
    exact h1.symm
  let e : Fin 5 ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  exact ⟨b0 ∘ e, T, ⟨hb0l.comp e e.injective, hT, fun u w h => hTG h⟩⟩

end PL.F2
