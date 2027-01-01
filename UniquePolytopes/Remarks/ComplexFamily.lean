/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Solution
public import UniquePolytopes.Statements
public import UniquePolytopes.Remarks.FlagCountExact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Complex solutions near P(a,b): the local dimension is at least ab

HAND PROOF. Let `P` be a polytope with vertices `x_i = (1, v_i)` and facet forms `a_F`, and let `W` be a set of vertices. Call a vertex rigid if it is not in `W`, and a facet rigid if it contains no vertex of `W`.
Suppose that the graph of the non-incident pairs is connected on the rigid nodes, and that each other node is joined to a rigid one. Choose the five fixed vertices among the rigid ones, and choose a spanning tree
in which each node that is not rigid has only one edge, to a rigid node. Now replace the normalized system by the following one, which has more restrictions: all rigid vertices and all rigid facet forms have their
values at the realization; the incidences of the facets that are not rigid; and the equations of the tree edges at the nodes that are not rigid. Each equation of the normalized system lies in the ideal of the new
one. With `w` the number of elements of `W` and `m` the number of the facets that are not rigid, the new system has `5 (w + m)` unknowns that are free, `sum |V(F)|` incidences and at most `w + m` equations of the
tree. By Krull's theorem the local dimension at the realization is at least `4 w - sum (|V(F)| - 4)`, where the sum is over the facets that contain a vertex of `W`.
For `P(a,b)` let `W` be the set of the `2ab` caps `W_1`, `W_2` of the copies. No open cell of the grid is in their rims. So a facet that contains one of them is one of the `7ab` marked facets, which have five
vertices, or it has at most four vertices. Hence the bound is `8ab - 7ab = ab`. The graph is connected on the rigid nodes: two vertices `v_s`, `v_t` are not on the facet of an open cell in another column; for each vertex there
is an open cell whose facet does not contain it; and no facet contains all `v_t`.
Now let `P(a,b)` be isolated over the complex numbers, with the polynomial `h`. A solution of the normalized system with `h` not zero is equivalent to the realization, and by the normalization it is the realization. The smaller
solution set of the new system has the same property, so by Krull's theorem the new system has at least as many equations as unknowns. The count above gives `ab = 0`.

PRINTED TEXT.
Proposition 12.8:
Let $P$ be a projectively unique $4$-polytope that is not a pyramid. Parts (a) to (c) hold for each choice of the five vertices and of the tree.
(a) The point $p$ has a neighbourhood that contains no other real point of $Z$.
(b) The dimension of $Z$ at $p$ is at least $4(f_0+f_3)-f_{03}-24$.
(c) Let $P=P(t,t)$ with $t\ge1$, so $f_0=6t^2+186t+1201$. The dimension of $Z$ at $p$ is at least $t^2-186t-1214$. For each real number $c<\frac16$ it is at least $cf_0$ if $t$ is sufficiently large.
(d) Let $P=P(a,b)$ with $a,b\ge1$. For a suitable choice of the five vertices and of the tree the dimension of $Z$ at $p$ is at least $ab$. The polytope $P(a,b)$ is not isolated over $\mathbb{C}$.

STATEMENTS.
* `complex_family` : for each `P` that is `P(a,b)` and for each choice of facet forms there are `B` (five vertices with independent vectors) and `T` (a spanning tree of the graph of the non-incident pairs) such that the local dimension of the complex solution set of the normalized system at the realization is at least `ab`.
* `not_isolated` : for `a, b >= 1` the polytope `P(a,b)` is not isolated over `C`, with the definition `IsolatedOverC` of `UniquePolytopes.Challenge`.
The numbers `a`, `b` are natural numbers; in `complex_family` 0 is allowed and gives a trivial statement.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* `complex_family` : SAME, for the first sentence of part (d). `a = 0` or `b = 0` is allowed and trivial.
* `not_isolated` : SAME, for the second sentence of part (d).
-/

open MvPolynomial Module

namespace UniquePolytopes.Strength

section general

open PL.F2 PT4Fin PT4FlagC PT4FlagP

theorem locDim_mono {σ : Type} {I J : Ideal (MvPolynomial σ ℂ)} (h : I ≤ J) (p : σ → ℂ) : LocDim J p ≤ LocDim I p :=
  ringKrullDim_le_of_surjective (Ideal.Quotient.factor (Ideal.map_mono h)) (Ideal.Quotient.factor_surjective _)

/-- the polynomials that are equal to their value at `p` modulo `J` -/
noncomputable def fixed {σ : Type} (J : Ideal (MvPolynomial σ ℂ)) (p : σ → ℂ) : Subring (MvPolynomial σ ℂ) :=
  RingHom.eqLocus (Ideal.Quotient.mk J) ((Ideal.Quotient.mk J).comp (C.comp (eval p)))

theorem fixed_X {σ : Type} {J : Ideal (MvPolynomial σ ℂ)} {p : σ → ℂ} {s : σ} (h : X s - C (p s) ∈ J) : X s ∈ fixed J p := by
  show Ideal.Quotient.mk J (X s) = Ideal.Quotient.mk J (C (eval p (X s)))
  rw [eval_X]; exact Ideal.Quotient.eq.2 h

theorem fixed_C {σ : Type} {J : Ideal (MvPolynomial σ ℂ)} {p : σ → ℂ} (c : ℂ) : C c ∈ fixed J p := by
  show Ideal.Quotient.mk J (C c) = Ideal.Quotient.mk J (C (eval p (C c)))
  rw [eval_C]

theorem fixed_zero {σ : Type} {J : Ideal (MvPolynomial σ ℂ)} {p : σ → ℂ} {q : MvPolynomial σ ℂ} (h : q ∈ fixed J p) (h0 : eval p q = 0) : q ∈ J := by
  have h : Ideal.Quotient.mk J q = Ideal.Quotient.mk J (C (eval p q)) := h
  rw [h0, map_zero, map_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.1 h

variable {ι : Type} {d : ℕ} {v : ι → Fin d → ℝ} {b : Fct v → ℝ} {a : Fct v → Fin d → ℝ}

/-- the facet contains no vertex of `W` -/
def Rig (W : Set ι) (F : Fct v) : Prop := ∀ j ∈ F.1, j ∉ W

/-- the graph of the non-incident pairs -/
def Gam (v : ι → Fin d → ℝ) : SimpleGraph (ι ⊕ Fct v) where
  Adj := fun u w => ∃ i F, ((u = .inl i ∧ w = .inr F) ∨ (w = .inl i ∧ u = .inr F)) ∧ i ∉ F.1
  symm := ⟨fun _ _ ⟨i, F, h, h'⟩ => ⟨i, F, h.symm, h'⟩⟩
  loopless := ⟨fun u ⟨i, F, h, _⟩ => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> cases h2⟩

theorem gam_vf {i : ι} {F : Fct v} (h : i ∉ F.1) : (Gam v).Adj (.inl i) (.inr F) := ⟨i, F, Or.inl ⟨rfl, rfl⟩, h⟩

/-- five independent vectors among the vertices that are not in `W` -/
theorem basis_off (hf : FacetForms v b a) (W : Set ι) (h : ι) (hW : h ∉ W) (F : Fct v) (hF : Rig W F) (hh : h ∉ F.1) [Finite ι] :
    ∃ B : Fin (d + 1) → ι, LinearIndependent ℝ (hom v ∘ B) ∧ ∀ j, B j ∉ W := by
  classical
  let U : Submodule ℝ (Eh d) := Submodule.span ℝ (Set.range fun i : {i // i ∉ W} => hom v i.1)
  let S : Submodule ℝ (Eh d) := Submodule.span ℝ (hom v '' F.1)
  let L := forms (base v b a) F
  have hS : S ≤ LinearMap.ker L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    show L (1, v i) = 0
    rw [forms_base]; exact (hf F i).2.2 hi
  have hSU : S ≤ U := by
    refine Submodule.span_mono ?_
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨⟨i, hF i hi⟩, rfl⟩
  have hU : hom v h ∈ U := Submodule.subset_span ⟨⟨h, hW⟩, rfl⟩
  have hn : hom v h ∉ S := fun k => hh ((hf F h).2.1 (by rw [← forms_base]; exact hS k))
  have lt : S < U := lt_of_le_of_ne hSU fun e => hn (e ▸ hU)
  have r1 : finrank ℝ S = d := F.2.2
  have r2 := Submodule.finrank_lt_finrank_of_lt lt
  have top : U = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by rw [finrank_Eh]; omega))
  obtain ⟨κ, b0, hb0i, hb0s, hb0l⟩ := exists_linearIndependent' ℝ (fun i : {i // i ∉ W} => hom v i.1)
  have : Finite κ := Finite.of_injective b0 hb0i
  have : Fintype κ := Fintype.ofFinite κ
  have hκ : Fintype.card κ = d + 1 := by
    have h1 := finrank_span_eq_card hb0l
    rw [hb0s] at h1
    have h1 : finrank ℝ U = _ := h1
    rw [top, finrank_top, finrank_Eh] at h1
    exact h1.symm
  let e : Fin (d + 1) ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  exact ⟨fun j => (b0 (e j)).1, hb0l.comp e e.injective, fun j => (b0 (e j)).2⟩

/-- **The normalized system has only one solution where equivalence holds.** -/
theorem one_solution {ι Φ : Type} {r : ℕ} (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) (b : Fin r → ι) (hbs : ⊤ ≤ Submodule.span ℂ (Set.range (x ∘ b)))
    (T : SimpleGraph (ι ⊕ Φ)) (hT : T.Connected) (hbip : ∀ u w, T.Adj u w → (∃ i F, u = .inl i ∧ w = .inr F) ∨ ∃ i F, w = .inl i ∧ u = .inr F)
    (hoff : ∀ i F, T.Adj (.inl i) (.inr F) → a F ⬝ᵥ x i ≠ 0) (x' : ι → Fin r → ℂ) (a' : Φ → Fin r → ℂ) (hE : Equivalent x a x' a') (hbas : ∀ j, x' (b j) = x (b j))
    (htree : ∀ i F, T.Adj (.inl i) (.inr F) → a' F ⬝ᵥ x' i = a F ⬝ᵥ x i) : x' = x ∧ a' = a := by
  classical
  have hx : Submodule.span ℂ (Set.range x) = ⊤ := top_le_iff.1 (hbs.trans (Submodule.span_mono (Set.range_comp_subset_range _ _)))
  obtain ⟨g, c, d, hc, hd⟩ := hE
  let ψ : ι ⊕ Φ → ℂ := Sum.elim c fun F => (d F)⁻¹
  have hstep : ∀ i F, T.Adj (.inl i) (.inr F) → c i = (d F)⁻¹ := by
    intro i F hadj
    have h1 := htree i F hadj
    rw [(hc i).2, dotProduct_smul, (hd F).2, smul_eq_mul] at h1
    have h2 : a F ⬝ᵥ x i ≠ 0 := by
      exact hoff i F hadj
    have h3 : c i * d F = 1 := mul_right_cancel₀ h2 (by rw [one_mul, mul_assoc]; exact h1)
    exact eq_inv_of_mul_eq_one_left h3
  have hψ : ∀ u w, T.Adj u w → ψ u = ψ w := by
    intro u w hadj
    rcases hbip u w hadj with ⟨i, F, e1, e2⟩ | ⟨i, F, e1, e2⟩
    · subst e1; subst e2; exact hstep i F hadj
    · subst e1; subst e2; exact (hstep i F hadj.symm).symm
  have hconst : ∀ u w, ψ u = ψ w := by
    intro u w
    obtain ⟨q⟩ := hT.preconnected u w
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
  exact ⟨hx', ha'⟩

/-- the same for the normalized system of a polytope -/
theorem sys_one [Fintype ι] {B : Fin (d + 1) → ι} {T : SimpleGraph (ι ⊕ Fct v)} (hf : FacetForms v b a) (hN : IsNorm v B T) (h : MvPolynomial ((ι ⊕ Fct v) × Fin (d + 1)) ℂ)
    (hU : ∀ (x' : ι → Fin (d + 1) → ℂ) (a' : Fct v → Fin (d + 1) → ℂ),
      (∀ F i, i ∈ F.1 → a' F ⬝ᵥ x' i = 0) → eval (pt x' a') h ≠ 0 → Equivalent (cx v) (fun F => cf (b F) (a F)) x' a')
    (z : Vars v → ℂ) (hz : ∀ k, eval z (sys v b a B T k) = 0) (hzh : eval z h ≠ 0) : z = toC (base v b a) := by
  classical
  let x' : ι → Fin (d + 1) → ℂ := fun i k => z (.inl i, k)
  let a' : Fct v → Fin (d + 1) → ℂ := fun F k => z (.inr F, k)
  have hzp : z = pt x' a' := by funext ⟨s, k⟩; cases s <;> rfl
  rw [hzp] at hz hzh
  have hbs : ⊤ ≤ Submodule.span ℂ (Set.range (cx v ∘ B)) := by
    have h1 : Submodule.span ℝ (Set.range (hom (v ∘ B))) = ⊤ := hN.indep.span_eq_top_of_card_eq_finrank' (by rw [finrank_Eh, Fintype.card_fin])
    exact (span_cx (v ∘ B) h1).ge
  have hE := hU x' a' (fun F i hi => by
    have := hz (.inl ⟨(F, i), hi⟩)
    simpa only [sys, Sum.elim_inl, eval_val] using this) hzh
  obtain ⟨e1, e2⟩ := one_solution (cx v) (fun F => cf (b F) (a F)) B hbs T hN.tree.connected
    (fun u w k => by
      obtain ⟨i, F, h1 | h1, -⟩ := hN.edge u w k
      exacts [Or.inl ⟨i, F, h1⟩, Or.inr ⟨i, F, h1⟩])
    (fun i F k => by
      obtain ⟨i', F', h1 | h1, h2⟩ := hN.edge _ _ k
      · rw [Sum.inl.injEq, Sum.inr.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rw [cf_cx]
        exact fun h0 => h2 ((hf _ _).2.1 (by exact_mod_cast h0))
      · exact absurd h1.1 (by simp))
    x' a' hE
    (fun j => by
      funext k
      have := hz (.inr (.inl (j, k)))
      simp only [sys, Sum.elim_inr, Sum.elim_inl, map_sub, eval_X, eval_C] at this
      exact sub_eq_zero.1 this)
    (fun i F hadj => by
      have h1 := hz (.inr (.inr ⟨s(.inl i, .inr F), hadj⟩))
      have h2 : s((Quot.out s((.inl i : ι ⊕ Fct v), (.inr F : ι ⊕ Fct v))).1, (Quot.out s((.inl i : ι ⊕ Fct v), (.inr F : ι ⊕ Fct v))).2) = s(.inl i, .inr F) :=
        Quot.out_eq _
      rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · simp only [sys, Sum.elim_inr, h3, h4, edgePoly, map_sub, eval_val, eval_C] at h1
        exact sub_eq_zero.1 h1
      · simp only [sys, Sum.elim_inr, h3, h4, edgePoly, map_sub, eval_val, eval_C] at h1
        exact sub_eq_zero.1 h1)
  rw [hzp, toC_base, e1, e2]

/-- **The local dimension relative to a set of vertices.** -/
theorem family [Finite ι] (hf : FacetForms v b a) (W A : Set ι) (h : ι) (hA : h ∈ A) (AW : ∀ i ∈ A, i ∉ W)
    (c1 : ∀ i ∈ A, ∃ F : Fct v, Rig W F ∧ i ∉ F.1 ∧ h ∉ F.1) (c2 : ∀ i, ∃ F : Fct v, Rig W F ∧ i ∉ F.1) (c3 : ∀ F : Fct v, ∃ j ∈ A, j ∉ F.1)
    (n : ℕ) (cnt : n + Nat.card {p : Fct v × ι // p.2 ∈ p.1.1 ∧ ¬ Rig W p.1} ≤ d * (Nat.card W + Nat.card {F : Fct v // ¬ Rig W F})) :
    ∃ B T, IsNorm v B T ∧ (n : WithBot ℕ∞) ≤ LocDim (Ideal.span (Set.range (sys v b a B T))) (toC (base v b a)) ∧
      ∀ h : MvPolynomial (Vars v) ℂ, eval (toC (base v b a)) h ≠ 0 → (∀ z, (∀ k, eval z (sys v b a B T k) = 0) → eval z h ≠ 0 → z = toC (base v b a)) → n = 0 := by
  classical
  let Rn : ι ⊕ Fct v → Prop := Sum.elim (fun i => i ∉ W) (Rig W)
  have ex : ∀ u, ∃ m, ¬ Rn u → (Rn m ∧ (Gam v).Adj u m) := by
    rintro (i | F)
    · obtain ⟨F, h1, h2⟩ := c2 i
      exact ⟨.inr F, fun _ => ⟨h1, gam_vf h2⟩⟩
    · obtain ⟨j, h1, h2⟩ := c3 F
      exact ⟨.inl j, fun _ => ⟨AW j h1, (gam_vf h2).symm⟩⟩
  choose φ hφ using ex
  let G : SimpleGraph (ι ⊕ Fct v) :=
    { Adj := fun u w => (Gam v).Adj u w ∧ ((Rn u ∧ Rn w) ∨ (¬ Rn u ∧ w = φ u) ∨ (¬ Rn w ∧ u = φ w))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with h | h | h
        exacts [Or.inl h.symm, Or.inr (Or.inr h), Or.inr (Or.inl h)]⟩⟩
      loopless := ⟨fun u h => (Gam v).loopless.irrefl u h.1⟩ }
  have rA : ∀ i ∈ A, G.Reachable (.inl h) (.inl i) := by
    intro i hi
    obtain ⟨F, h1, h2, h3⟩ := c1 i hi
    have e1 : G.Adj (.inl h) (.inr F) := ⟨gam_vf h3, Or.inl ⟨AW h hA, h1⟩⟩
    have e2 : G.Adj (.inr F) (.inl i) := ⟨(gam_vf h2).symm, Or.inl ⟨h1, AW i hi⟩⟩
    exact e1.reachable.trans e2.reachable
  have rR : ∀ u, Rn u → G.Reachable (.inl h) u := by
    have rF : ∀ F : Fct v, Rig W F → G.Reachable (.inl h) (.inr F) := by
      intro F hF
      obtain ⟨j, h1, h2⟩ := c3 F
      have e1 : G.Adj (.inl j) (.inr F) := ⟨gam_vf h2, Or.inl ⟨AW j h1, hF⟩⟩
      exact (rA j h1).trans e1.reachable
    rintro (i | F) hu
    · obtain ⟨F, h1, h2⟩ := c2 i
      have e1 : G.Adj (.inr F) (.inl i) := ⟨(gam_vf h2).symm, Or.inl ⟨h1, hu⟩⟩
      exact (rF F h1).trans e1.reachable
    · exact rF F hu
  have hG : G.Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable G).2 ⟨.inl h, fun u => ?_⟩
    by_cases hu : Rn u
    · exact rR u hu
    · obtain ⟨h1, h2⟩ := hφ u hu
      have e1 : G.Adj (φ u) u := ⟨h2.symm, Or.inr (Or.inr ⟨hu, rfl⟩)⟩
      exact (rR _ h1).trans e1.reachable
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  obtain ⟨F0, f1, f2⟩ := c2 h
  obtain ⟨B, hB, hBW⟩ := basis_off hf W h (AW h hA) F0 f1 f2
  have hN : IsNorm v B T := ⟨hB, hT, fun u w k => (hTG k).1⟩
  refine ⟨B, T, hN, ?_⟩
  let p := toC (base v b a)
  let K : Type := ({u // Rn u} × Fin (d + 1)) ⊕ ({p : Fct v × ι // p.2 ∈ p.1.1 ∧ ¬ Rig W p.1} ⊕ {u // ¬ Rn u})
  let f : K → MvPolynomial (Vars v) ℂ := Sum.elim (fun s => X (s.1.1, s.2) - C (p (s.1.1, s.2)))
    (Sum.elim (fun q => sys v b a B T (.inl ⟨q.1, q.2.1⟩))
      (fun u => if e : s(u.1, φ u.1) ∈ T.edgeSet then sys v b a B T (.inr (.inr ⟨_, e⟩)) else 0))
  let J := Ideal.span (Set.range f)
  have hJ : ∀ k, f k ∈ J := fun k => Ideal.subset_span ⟨k, rfl⟩
  have hX : ∀ u, Rn u → ∀ k, (X (u, k) : MvPolynomial (Vars v) ℂ) ∈ fixed J p := fun u hu k => fixed_X (hJ (.inl (⟨u, hu⟩, k)))
  have hval : ∀ F i, Rig W F → i ∉ W → (val F i : MvPolynomial (Vars v) ℂ) ∈ fixed J p := fun F i h1 h2 =>
    Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hX (.inr F) h1 k) (hX (.inl i) h2 k)
  have hedge : ∀ u w, Rn u → Rn w → edgePoly (cx v) (fun F => cf (b F) (a F)) u w ∈ fixed J p := by
    rintro (i | F) (i' | F') h1 h2
    · exact Subring.zero_mem _
    · exact Subring.sub_mem _ (hval _ _ h2 h1) (fixed_C _)
    · exact Subring.sub_mem _ (hval _ _ h1 h2) (fixed_C _)
    · exact Subring.zero_mem _
  have le : Ideal.span (Set.range (sys v b a B T)) ≤ J := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    have z := sys_zero (B := B) (T := T) hf k
    rcases k with q | q | e
    · by_cases hq : Rig W q.1.1
      · exact fixed_zero (hval _ _ hq (hq _ q.2)) z
      · exact hJ (.inr (.inl ⟨q.1, q.2, hq⟩))
    · refine fixed_zero ?_ z
      exact Subring.sub_mem _ (hX (.inl (B q.1)) (hBW q.1) q.2) (fixed_C _)
    · have he : e.1 = s((Quot.out e.1).1, (Quot.out e.1).2) := (Quot.out_eq e.1).symm
      have hadj : T.Adj (Quot.out e.1).1 (Quot.out e.1).2 := by
        have := e.2; rw [he] at this; exact this
      have key : ∀ u, ¬ Rn u → e.1 = s(u, φ u) → sys v b a B T (.inr (.inr e)) ∈ J := by
        intro u hu h1
        have h2 : s(u, φ u) ∈ T.edgeSet := h1 ▸ e.2
        have h3 := hJ (.inr (.inr ⟨u, hu⟩))
        have h4 : f (.inr (.inr ⟨u, hu⟩)) = sys v b a B T (.inr (.inr ⟨_, h2⟩)) := dite_eq_left h2
        rw [h4] at h3
        have h5 : e = ⟨_, h2⟩ := Subtype.ext h1
        rw [h5]; exact h3
      rcases (hTG hadj).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact fixed_zero (hedge _ _ h1 h2) z
      · exact key _ h1 (by rw [← h2]; exact he)
      · exact key _ h1 (by rw [← h2, Sym2.eq_swap]; exact he)
  have := Fintype.ofFinite (Vars v)
  have : Finite K := inferInstance
  have := Fintype.ofFinite K
  suffices hs : (∀ k, eval p (f k) = 0) ∧ n + Fintype.card K ≤ Fintype.card (Vars v) by
    refine ⟨(locDim_ge f p hs.1 n hs.2).trans (locDim_mono le p), fun h hh hz => ?_⟩
    have h1 := card_le_of_isolated f p hs.1 h hh fun z z1 z2 => hz z (fun k => ?_) z2
    · omega
    · have h2 : sys v b a B T k ∈ J := le (Ideal.subset_span ⟨k, rfl⟩)
      have h3 : J ≤ RingHom.ker (eval z) := Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact z1 k)
      exact h3 h2
  constructor
  · rintro (s | q | u)
    · show eval p (X _ - C _) = 0
      rw [map_sub, eval_X, eval_C, sub_self]
    · exact sys_zero (B := B) (T := T) hf (.inl ⟨q.1, q.2.1⟩)
    · by_cases e : s(u.1, φ u.1) ∈ T.edgeSet
      · have h4 : f (.inr (.inr u)) = sys v b a B T (.inr (.inr ⟨_, e⟩)) := dite_eq_left e
        rw [h4]; exact sys_zero (B := B) (T := T) hf _
      · have h4 : f (.inr (.inr u)) = 0 := dite_eq_right e
        rw [h4]; exact map_zero _
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_vars]
    have k1 : Nat.card K = Nat.card {u // Rn u} * (d + 1) + (Nat.card {p : Fct v × ι // p.2 ∈ p.1.1 ∧ ¬ Rig W p.1} + Nat.card {u // ¬ Rn u}) := by
      rw [Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (d + 1)), Fintype.card_fin]
    have k2 : Nat.card {u // Rn u} + Nat.card {u // ¬ Rn u} = Nat.card ι + Nat.card (Fct v) := by
      rw [← Nat.card_sum, ← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl Rn)
    have k3 : Nat.card {u // ¬ Rn u} = Nat.card W + Nat.card {F : Fct v // ¬ Rig W F} := by
      rw [← Nat.card_sum]
      refine Nat.card_congr ((Equiv.subtypeSum).trans (Equiv.sumCongr (Equiv.subtypeEquivRight fun i => ?_) (Equiv.refl _)))
      exact not_not
    rw [k1, ← k2]
    rw [← k3] at cnt
    nlinarith only [cnt]

end general

section special

open PT4.Red (T)
open PT4.Arith PT4.Acn PT4.PapForm PL.U3
open PL.F2 (LocDim sys toC base IsNorm)
open PT4FlagP (FacetForms)

noncomputable section

/-- the caps without rim cells -/
def Wset (a b : ℕ) : Set (Nms a b) := Set.range fun g : {g : Gi a b // 4 ≤ (g.2.2 : ℕ)} => (.inr (.inr (.inl g.1)) : Nms a b)

variable {a b : ℕ}

theorem cset_rig (x : Cel a b) : ∀ j ∈ cset x, j ∉ Wset a b := by
  rintro _ hj ⟨g, rfl⟩
  have h1 := rim_gad g.1
  rw [ite_eq_right (by have := g.2; omega), Nat.le_zero, Set.ncard_eq_zero (Set.toFinite _)] at h1
  have h2 : x ∈ {x : Cel a b | rim (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inl g.1) x.1 x.2} := hj
  rw [h1] at h2; exact h2

theorem facet_avoid {Z : Set (Nms a b)} (hZ : PT4Fin.IsFacet (acn a b) Z) : ∃ t, (.inl t : Nms a b) ∉ Z := by
  by_contra hc
  push Not at hc
  have hn : 100 ≤ nn (17 * a + 1) ∅ := by rw [nA_eq]; omega
  have big : 100 ≤ Z.ncard := by
    have h1 : (Set.range (Sum.inl : _ → Nms a b)).ncard = nn (17 * a + 1) ∅ := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ, Nat.card_zmod]
    have h2 : (Set.range (Sum.inl : _ → Nms a b)).ncard ≤ Z.ncard := Set.ncard_le_ncard (by rintro _ ⟨t, rfl⟩; exact hc t) (Set.toFinite _)
    omega
  rcases classify hZ.1 hZ.2.1 hZ.2.2 with ⟨t, r, -, e⟩ | ⟨s, e⟩ | h
  · have h1 : (Sum.inl (t + 1) : Nms a b) ∈ cset (t, r) := by have := hc (t + 1); rw [e] at this; exact this
    have hn3 : 3 ≤ nn (17 * a + 1) ∅ := by omega
    rcases h1 with h1 | h1
    · have h1 : t = t + 1 := h1
      exact sub_one_ne (by omega) (t + 1) (by rw [add_sub_cancel_right]; exact h1)
    · have h1 : t = t + 1 + 1 := h1
      exact two_ne hn3 (t + 1) (by rw [add_sub_cancel_right]; exact h1.symm)
  · have := mset_ncard s
    have e' : Z = mset s := e
    rw [e', this] at big; omega
  · omega

theorem facet_card {Z : Set (Nms a b)} (hZ : PT4Fin.IsFacet (acn a b) Z) (hW : ¬ ∀ j ∈ Z, j ∉ Wset a b) : Z.ncard ≤ 4 ∨ ∃ s : Gs a b, Z = mset s := by
  rcases classify hZ.1 hZ.2.1 hZ.2.2 with ⟨t, r, -, e⟩ | ⟨s, e⟩ | h
  · exact absurd (by have h1 : Z = cset (t, r) := e
                     rw [h1]; exact cset_rig _) hW
  · exact Or.inr ⟨s, e⟩
  · exact Or.inl h

/-- the number of the incidences of the facets that contain one of the caps -/
theorem pairs_le (a b : ℕ) : Nat.card {p : {Z : Set (Nms a b) // PT4Fin.IsFacet (acn a b) Z} × Nms a b // p.2 ∈ p.1.1 ∧ ¬ ∀ j ∈ p.1.1, j ∉ Wset a b} ≤
    4 * Nat.card {F : {Z : Set (Nms a b) // PT4Fin.IsFacet (acn a b) Z} // ¬ ∀ j ∈ F.1, j ∉ Wset a b} + 7 * (a * b) := by
  classical
  let Q := {F : {Z : Set (Nms a b) // PT4Fin.IsFacet (acn a b) Z} // ¬ ∀ j ∈ F.1, j ∉ Wset a b}
  let : Fintype Q := Fintype.ofFinite _
  let e : {p : {Z : Set (Nms a b) // PT4Fin.IsFacet (acn a b) Z} × Nms a b // p.2 ∈ p.1.1 ∧ ¬ ∀ j ∈ p.1.1, j ∉ Wset a b} ≃ Σ F : Q, F.1.1 :=
    { toFun := fun p => ⟨⟨p.1.1, p.2.2⟩, ⟨p.1.2, p.2.1⟩⟩
      invFun := fun q => ⟨(q.1.1, q.2.1), q.2.2, q.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  let M : Finset Q := Finset.univ.filter fun F => ∃ s : Gs a b, F.1.1 = mset s
  have hM : M.card ≤ 7 * (a * b) := by
    have h1 : ∀ F ∈ M, ∃ s : Gs a b, F.1.1 = mset s := fun F hF => (Finset.mem_filter.1 hF).2
    choose g hg using h1
    have h2 : M.card ≤ Fintype.card (Gs a b) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_le_of_injective (fun F : M => g F.1 F.2) fun F F' h => ?_
      refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      have h : g F.1 F.2 = g F'.1 F'.2 := h
      rw [hg F.1 F.2, hg F'.1 F'.2, h]
    refine h2.trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  calc ∑ F : Q, Nat.card F.1.1 ≤ ∑ F : Q, (4 + if F ∈ M then 1 else 0) := by
        refine Finset.sum_le_sum fun F _ => ?_
        rw [Nat.card_coe_set_eq]
        rcases facet_card F.1.2 F.2 with h | ⟨s, h⟩
        · omega
        · have : F ∈ M := Finset.mem_filter.2 ⟨Finset.mem_univ _, s, h⟩
          rw [ite_eq_left this, h, mset_ncard]
    _ = 4 * Nat.card Q + M.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ _ := Nat.add_le_add_left hM _

theorem wset_card (a b : ℕ) : 2 * (a * b) ≤ Nat.card (Wset a b) := by
  let f : Fin a × Fin b × Fin 2 → Wset a b := fun g => ⟨_, ⟨⟨(g.1, g.2.1, ⟨(g.2.2 : ℕ) + 4, by have := g.2.2.isLt; omega⟩), Nat.le_add_left _ _⟩, rfl⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ h
    have h1 := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h)))
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h1
    obtain ⟨h1, h2, h3⟩ := h1
    rw [h1, h2, Fin.ext (by omega : (k : ℕ) = k')]
  have := Nat.card_le_card_of_injective f hf
  refine le_trans (le_of_eq ?_) this
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]; ring

theorem avoid_two (t : ZMod (nn (17 * a + 1) ∅)) : ∃ x : Cel a b, ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) x.1 x.2 ∧ (.inl t : Nms a b) ∉ cset x ∧ (.inl 0 : Nms a b) ∉ cset x := by
  classical
  have hn : 100 ≤ nn (17 * a + 1) ∅ := by rw [nA_eq]; omega
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ({t, t + 1, 0, 0 + 1} : Finset (ZMod (nn (17 * a + 1) ∅))) := by
    by_contra hk
    push Not at hk
    have h1 := Finset.card_le_card (fun c _ => hk c : (Finset.univ : Finset (ZMod (nn (17 * a + 1) ∅))) ⊆ _)
    rw [Finset.card_univ, ZMod.card] at h1
    have h2 := Finset.card_le_four (a := t) (b := t + 1) (c := (0 : ZMod (nn (17 * a + 1) ∅))) (d := 0 + 1)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  obtain ⟨r, hr, -, -⟩ := col_free (gad_sys a b) c 0 0
  exact ⟨(c, r), hr, fun h => h.elim hc.1 hc.2.1, fun h => h.elim hc.2.2.1 hc.2.2.2⟩

/-- **Complex solutions near `P(a,b)`.** For a suitable normalization the local dimension of the complex solution set at the realization is at least `ab`. -/
theorem complex_family_aux (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {β : PT4Fin.Fct P → ℝ} {α : PT4Fin.Fct P → Fin 4 → ℝ} (hf : FacetForms P β α) :
    ∃ B Tr, IsNorm P B Tr ∧ ((a * b : ℕ) : WithBot ℕ∞) ≤ LocDim (Ideal.span (Set.range (sys P β α B Tr))) (toC (base P β α)) ∧
      ∀ h : MvPolynomial (PL.F2.Vars P) ℂ, eval (toC (base P β α)) h ≠ 0 → (∀ z, (∀ k, eval z (sys P β α B Tr k) = 0) → eval z h ≠ 0 → z = toC (base P β α)) → a * b = 0 := by
  classical
  have hPv := ((prop_acnunique a b).2 P hP).1
  have iso := proj_combIso (model_proj hP.isModel)
  have : Finite (NmP a b) := Finite.of_equiv _ (ren a b)
  let : Fintype (NmP a b) := Fintype.ofFinite _
  let σ := ren a b
  let e : {Z : Set (Nms a b) // PT4Fin.IsFacet (acn a b) Z} ≃ PT4Fin.Fct P := (facetEquiv iso).trans (Equiv.subtypeEquivRight (PT4Fin.isFacet_iff P hPv))
  have mem : ∀ F i, σ i ∈ (e F).1 ↔ i ∈ F.1 := fun F i => σ.injective.mem_set_image
  have rig : ∀ F, Rig (σ '' Wset a b) (e F) ↔ ∀ j ∈ F.1, j ∉ Wset a b := by
    intro F
    constructor
    · intro h j hj hw
      exact h (σ j) ((mem F j).2 hj) ⟨j, hw, rfl⟩
    · rintro h _ hj ⟨j, hw, rfl⟩
      exact h j ((mem F j).1 hj) hw
  let cf (x : Cel a b) (o : ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) x.1 x.2) : {Z : Set (Nms a b) // PT4Fin.IsFacet (acn a b) Z} := ⟨cset x, cset_facet x o⟩
  refine family hf (σ '' Wset a b) (σ '' Set.range Sum.inl) (σ (.inl 0)) ⟨_, ⟨0, rfl⟩, rfl⟩ ?_ ?_ ?_ ?_ (a * b) ?_
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨w, ⟨g, rfl⟩, h⟩
    cases σ.injective h
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    obtain ⟨x, o, h1, h2⟩ := avoid_two (a := a) (b := b) t
    exact ⟨e (cf x o), (rig _).2 (cset_rig x), fun h => h1 ((mem _ _).1 h), fun h => h2 ((mem _ _).1 h)⟩
  · intro i
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨t, r, o, h⟩ := out (gad_sys a b) i
    exact ⟨e (cf (t, r) o), (rig _).2 (cset_rig _), fun k => h ((mem _ _).1 k)⟩
  · intro F
    obtain ⟨F, rfl⟩ := e.surjective F
    obtain ⟨t, ht⟩ := facet_avoid F.2
    exact ⟨σ (.inl t), ⟨_, ⟨t, rfl⟩, rfl⟩, fun k => ht ((mem _ _).1 k)⟩
  · have h1 : Nat.card {p : PT4Fin.Fct P × NmP a b // p.2 ∈ p.1.1 ∧ ¬ Rig (σ '' Wset a b) p.1} =
        Nat.card {p : {Z : Set (Nms a b) // PT4Fin.IsFacet (acn a b) Z} × Nms a b // p.2 ∈ p.1.1 ∧ ¬ ∀ j ∈ p.1.1, j ∉ Wset a b} :=
      (Nat.card_congr ((e.prodCongr σ).subtypeEquiv fun p => and_congr (mem p.1 p.2).symm (not_congr (rig p.1).symm))).symm
    have h2 : Nat.card {F : PT4Fin.Fct P // ¬ Rig (σ '' Wset a b) F} =
        Nat.card {F : {Z : Set (Nms a b) // PT4Fin.IsFacet (acn a b) Z} // ¬ ∀ j ∈ F.1, j ∉ Wset a b} :=
      (Nat.card_congr (e.subtypeEquiv fun F => not_congr (rig F).symm)).symm
    have h3 : Nat.card (σ '' Wset a b) = Nat.card (Wset a b) := (Nat.card_congr (σ.image _)).symm
    rw [h1, h2, h3]
    have := pairs_le a b
    have := wset_card a b
    omega

/-- **Complex solutions near `P(a,b)`.** For a suitable normalization the local dimension of the complex solution set at the realization is at least `ab`. -/
theorem complex_family (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {β : PT4Fin.Fct P → ℝ} {α : PT4Fin.Fct P → Fin 4 → ℝ} (hf : FacetForms P β α) :
    ∃ B Tr, IsNorm P B Tr ∧ ((a * b : ℕ) : WithBot ℕ∞) ≤ LocDim (Ideal.span (Set.range (sys P β α B Tr))) (toC (base P β α)) := by
  obtain ⟨B, Tr, h1, h2, -⟩ := complex_family_aux a b hP hf
  exact ⟨B, Tr, h1, h2⟩

/-- **`P(a,b)` is not isolated over `ℂ`**, for all `a, b ≥ 1`. -/
theorem not_isolated (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) : ¬ Challenge.IsolatedOverC P := by
  classical
  rintro ⟨β, α, hf, h, hh, hU⟩
  have : Finite (NmP a b) := Finite.of_equiv _ (ren a b)
  let : Fintype (NmP a b) := Fintype.ofFinite _
  have hf' : FacetForms P β α := hf
  obtain ⟨B, Tr, h1, -, h3⟩ := complex_family_aux a b hP hf'
  have h4 := h3 h (fun k => hh ((congrArg (fun q => eval q h) (PL.F2.toC_base (v := P) (b := β) (a := α))).symm.trans k)) fun z z1 z2 => sys_one hf' h1 h hU z z1 z2
  exact absurd h4 (Nat.mul_pos ha hb).ne'

end

end special

end UniquePolytopes.Strength

#print axioms UniquePolytopes.Strength.complex_family
#print axioms UniquePolytopes.Strength.not_isolated
