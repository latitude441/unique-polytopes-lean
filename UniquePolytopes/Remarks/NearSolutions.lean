/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ComplexSolutions.NormalizedSystem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Section 1 (real solutions near `P`) and Section 12, around Proposition 12.8 (the point `p` of `Z`).

HAND PROOF. `near_real_solutions`. Near `P` the vectors `x_i'` span, have positive first coordinates and `a_F'(x_i') > 0` for `p_i` not on `F`. By `near_comb` they are positive multiples of
the vertices of a polytope of the same labelled type. This type is projectively unique, so a linear bijection `g` takes `x_i` to a multiple of `x_i'`. Both `a_F' ∘ g` and `a_F` are 0 on
the span of the facet, which has dimension `d`, so they are proportional, with a positive factor.
`equivalent_point_eq`. Let `x_i' = c_i g(x_i)`, `a_F' ∘ g = e_F a_F`. For each edge of the tree the normalization gives `a_F'(x_i') = a_F(x_i) ≠ 0`, so `c_i e_F = 1`. The tree is connected, so
all `c_i` and all `1/e_F` are one number `c`. The chosen vertices are fixed, so `g = c⁻¹` on a basis. So `x' = x` and `a' = a`.

FIDELITY. Printed (Section 1): "If $P$ is a projectively unique $4$-polytope that is not a pyramid, then $P$ is an isolated real solution of its normalized equations." An earlier version of the paper had the form before the normalization:
"Near $P$, each real solution of the incidence equations is an image of $P$ under a projective map." Lean
(`near_real_solutions`): for a projectively unique `d`-polytope there is an open set `U` of real vectors and forms that contains the system of `P`, and each system in `U` with all
incidences `a_F'(x_i') = 0` (`p_i` in `F`) is `x_i' = c_i g(x_i)`, `a_F' ∘ g = e_F a_F` with positive `c_i`, `e_F`. No normalization is assumed.
Lean needs no condition on pyramids and holds in each dimension `d`.
Printed (Section 12): "Let $Z$ be the set of all complex solutions. It contains $p$. By the computation in that proof, a point of $Z$ that is equivalent to $p$ is equal to $p$." and "no other
member of this family is equivalent to $p$". Lean (`equivalent_point_eq`): `p` satisfies the normalized system `sys`, and a complex solution of `sys` that is `Equivalent` to `p` is `p`. The
family of the second sentence is a part of `Z`, so its sentence follows.

Fidelity (verdict of a reader who did not write the file): `near_real_solutions` STRONGER: every dimension `d`, pyramids included, positive factors. `equivalent_point_eq` STRONGER: every dimension `d`, and only
a basis and a spanning tree are assumed.
-/

open MvPolynomial Module Topology

namespace UniquePolytopes.Text
open PT4Fin PT4FlagC PT4FlagP PL.F2
open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)
variable {ι : Type} {d : ℕ} {v : ι → Fin d → ℝ} {b : Fct v → ℝ} {a : Fct v → Fin d → ℝ}

/-- Near `P` each real solution of the incidence equations is an image of `P` under a projective map. -/
theorem near_real_solutions [Fintype ι] (hv : IsPolytope v) (hu : ProjectivelyUnique v) (hf : FacetForms v b a) :
    ∃ U : Set (Vars v → ℝ), IsOpen U ∧ base v b a ∈ U ∧ ∀ z ∈ U, (∀ F i, i ∈ F.1 → forms z F (vecs z i) = 0) →
      ∃ (g : Eh d ≃ₗ[ℝ] Eh d) (c : ι → ℝ) (e : Fct v → ℝ), (∀ i, 0 < c i ∧ vecs z i = c i • g (1, v i)) ∧
        ∀ F, 0 < e F ∧ ∀ y, forms z F (g y) = e F * forms (base v b a) F y := by
  classical
  have hs := span_of_affine v hv.1
  have hh : ∀ F i, 0 ≤ forms (base v b a) F (1, v i) ∧ (forms (base v b a) F (1, v i) = 0 ↔ i ∈ F.1) := fun F i => by
    rw [forms_base]; exact hf F i
  have hc : Continuous fun z : Vars v → ℝ => vecs z := by unfold vecs; fun_prop
  have hb : vecs (base v b a) = hom v := funext vecs_base
  have ht : Filter.Tendsto (fun z : Vars v → ℝ => vecs z) (𝓝 (base v b a)) (𝓝 (hom v)) := by
    have := hc.tendsto (base v b a)
    rwa [hb] at this
  have h2 := ht.eventually (near_comb v hv)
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
  -- the vectors still span
  have h4 : ∀ᶠ z in 𝓝 (base v b a), Submodule.span ℝ (Set.range (vecs z)) = ⊤ := by
    obtain ⟨κ, B, hBi, hBs, hBl⟩ := exists_linearIndependent' ℝ (hom v)
    have hκ : Finite κ := Finite.of_injective B hBi
    have := Fintype.ofFinite κ
    have hcard : Fintype.card κ = finrank ℝ (Eh d) := by
      have := finrank_span_eq_card hBl
      rw [hBs, hs, finrank_top] at this; exact this.symm
    have ho := (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := Eh d) (ι := κ)).mem_nhds (show (hom v ∘ B) ∈ {f : κ → Eh d | LinearIndependent ℝ f} from hBl)
    have hct : Filter.Tendsto (fun z : Vars v → ℝ => vecs z ∘ B) (𝓝 (base v b a)) (𝓝 (hom v ∘ B)) :=
      tendsto_pi_nhds.2 fun k => (tendsto_pi_nhds.1 ht) (B k)
    filter_upwards [hct.eventually ho] with z hz
    have h5 : Submodule.span ℝ (Set.range (vecs z ∘ B)) = ⊤ := LinearIndependent.span_eq_top_of_card_eq_finrank' hz hcard
    rw [eq_top_iff, ← h5]
    exact Submodule.span_mono (Set.range_comp_subset_range _ _)
  obtain ⟨U, hU, hUo, hUm⟩ := eventually_nhds_iff.1 ((h2.and h3).and h4)
  refine ⟨U, hUo, hUm, fun z hz hinc => ?_⟩
  obtain ⟨⟨g1, g2⟩, g3⟩ := hU z hz
  have hq : ∀ F i, 0 ≤ forms z F (vecs z i) ∧ (forms z F (vecs z i) = 0 ↔ i ∈ F.1) := fun F i => by
    by_cases hi : i ∈ F.1
    · exact ⟨(hinc F i hi).ge, iff_of_true (hinc F i hi) hi⟩
    · exact ⟨(g2 F i hi).le, iff_of_false (g2 F i hi).ne' hi⟩
  obtain ⟨w, k, hw, hwp, hwc⟩ := g1 (forms z) g3 hq
  obtain ⟨g, m, hg⟩ := hu ι w hwp (Equiv.refl ι) hwc
  have hyg : ∀ i, vecs z i = (k i * (m i)⁻¹) • g (1, v i) := fun i => by
    rw [show g (1, v i) = m i • hom w i from (hg i).2, smul_smul, mul_assoc, inv_mul_cancel₀ (hg i).1.ne', mul_one]
    exact (hw i).2
  have hF : ∀ F : Fct v, ∃ c : ℝ, 0 < c ∧ ∀ y, forms z F (g y) = c * forms (base v b a) F y := fun F => by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ F.1 := by
      by_contra hc
      push Not at hc
      exact F.ne_univ v hs (Set.eq_univ_of_forall hc)
    have hp : ∀ j, 0 < k j * (m j)⁻¹ := fun j => mul_pos (hw j).1 (inv_pos.2 (hg j).1)
    obtain ⟨c, hc⟩ := form_unique _ F.2.2 (forms (base v b a) F) ((forms z F).comp g.toLinearMap) (fun e => hi ((hh F i).2.1 (by rw [e]; rfl)))
      (zero_on_span v _ _ fun j hj => (hh F j).2.2 hj)
      (zero_on_span v _ _ fun j hj => by
        have h1 := (hq F j).2.2 hj
        rw [hyg j, map_smul, smul_eq_mul] at h1
        exact (mul_eq_zero.1 h1).resolve_left (hp j).ne')
    have hc' : ∀ y, forms z F (g y) = c * forms (base v b a) F y := fun y => LinearMap.congr_fun hc y
    refine ⟨c, ?_, hc'⟩
    have h1 := g2 F i hi
    rw [hyg i, map_smul, smul_eq_mul, hc'] at h1
    have h5 := (mul_pos_iff_of_pos_left (hp i)).1 h1
    by_contra h6
    exact absurd h5 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h6) (hh F i).1))
  choose e he he' using hF
  exact ⟨g, _, e, fun i => ⟨mul_pos (hw i).1 (inv_pos.2 (hg i).1), hyg i⟩, fun F => ⟨he F, he' F⟩⟩

variable {B : Fin (d + 1) → ι} {T : SimpleGraph (ι ⊕ Fct v)}

/-- `Z` contains `p`, and a point of `Z` that is equivalent to `p` is `p`. -/
theorem equivalent_point_eq [Fintype ι] (hf : FacetForms v b a) (hN : IsNorm v B T) :
    (∀ k, eval (toC (base v b a)) (sys v b a B T k) = 0) ∧
    ∀ z : Vars v → ℂ, (∀ k, eval z (sys v b a B T k) = 0) →
      Equivalent (cx v) (fun F => cf (b F) (a F)) (fun i k => z (.inl i, k)) (fun F k => z (.inr F, k)) → z = toC (base v b a) := by
  refine ⟨sys_zero hf, fun z hz ⟨g, c, e, hc, he⟩ => ?_⟩
  let x' : ι → Fin (d + 1) → ℂ := fun i k => z (.inl i, k)
  let a' : Fct v → Fin (d + 1) → ℂ := fun F k => z (.inr F, k)
  have hzp : z = pt x' a' := by funext ⟨s, k⟩; cases s <;> rfl
  have hbas : ∀ j, x' (B j) = cx v (B j) := fun j => by
    funext k
    have := hz (.inr (.inl (j, k)))
    simp only [sys, Sum.elim_inr, Sum.elim_inl, map_sub, eval_X, eval_C] at this
    exact sub_eq_zero.1 this
  have htree : ∀ i F, T.Adj (.inl i) (.inr F) → a' F ⬝ᵥ x' i = cf (b F) (a F) ⬝ᵥ cx v i := by
    intro i F hadj
    have h1 := hz (.inr (.inr ⟨s(.inl i, .inr F), hadj⟩))
    rw [hzp] at h1
    have h2 : s((Quot.out s((.inl i : ι ⊕ Fct v), (.inr F : ι ⊕ Fct v))).1, (Quot.out s((.inl i : ι ⊕ Fct v), (.inr F : ι ⊕ Fct v))).2) = s(.inl i, .inr F) :=
      Quot.out_eq _
    rw [Sym2.eq_iff] at h2
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    all_goals
      simp only [sys, Sum.elim_inr, h3, h4, edgePoly, map_sub, eval_val, eval_C] at h1
      exact sub_eq_zero.1 h1
  have hbs : Submodule.span ℂ (Set.range (cx v ∘ B)) = ⊤ := by
    have hs : Submodule.span ℝ (Set.range (hom v ∘ B)) = ⊤ := hN.indep.span_eq_top_of_card_eq_finrank' (by rw [finrank_Eh, Fintype.card_fin])
    exact span_cx (v ∘ B) hs
  let ψ : ι ⊕ Fct v → ℂ := Sum.elim c fun F => (e F)⁻¹
  have hstep : ∀ i F, T.Adj (.inl i) (.inr F) → c i = (e F)⁻¹ := by
    intro i F hadj
    have h1 := htree i F hadj
    have h0 : a' F ⬝ᵥ x' i = c i * e F * (cf (b F) (a F) ⬝ᵥ cx v i) := by
      have := (he F).2 (cx v i)
      rw [show x' i = c i • g (cx v i) from (hc i).2, dotProduct_smul, smul_eq_mul, mul_assoc]; exact congrArg _ this
    have h2 : cf (b F) (a F) ⬝ᵥ cx v i ≠ 0 := by
      obtain ⟨i', F', ⟨e1, e2⟩ | ⟨e1, e2⟩, h3⟩ := hN.edge _ _ hadj
      · cases e1; cases e2
        rw [cf_cx]; exact fun h => h3 ((hf _ _).2.1 (by exact_mod_cast h))
      · cases e1
    rw [h0] at h1
    exact eq_inv_of_mul_eq_one_left (mul_right_cancel₀ h2 (by rw [one_mul]; exact h1))
  have hψ : ∀ u w, T.Adj u w → ψ u = ψ w := by
    intro u w hadj
    obtain ⟨i, F, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ := hN.edge u w hadj
    · exact hstep i F hadj
    · exact (hstep i F hadj.symm).symm
  have hconst : ∀ u w, ψ u = ψ w := by
    intro u w
    obtain ⟨q⟩ := hN.tree.connected.preconnected u w
    induction q with
    | nil => rfl
    | cons hadj _ ih => exact (hψ _ _ hadj).trans ih
  have hg : ∀ (i₀ : ι) (y : Fin (d + 1) → ℂ), g y = (c i₀)⁻¹ • y := by
    intro i₀ y
    have hy : y ∈ Submodule.span ℂ (Set.range (cx v ∘ B)) := by rw [hbs]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      have h1 : x' (B j) = c (B j) • g (cx v (B j)) := (hc (B j)).2
      rw [hbas, show c (B j) = c i₀ from hconst (.inl (B j)) (.inl i₀)] at h1
      show g (cx v (B j)) = (c i₀)⁻¹ • cx v (B j)
      rw [eq_inv_smul_iff₀ (hc i₀).1]; exact h1.symm
    | zero => simp
    | add y z _ _ h1 h2 => rw [map_add, h1, h2, smul_add]
    | smul t y _ h1 => rw [map_smul, h1, smul_comm]
  have hx' : x' = cx v := by
    funext i
    rw [show x' i = c i • g (cx v i) from (hc i).2, hg i, smul_smul, mul_inv_cancel₀ (hc i).1, one_smul]
  have ha' : a' = fun F => cf (b F) (a F) := by
    funext F
    apply dotProduct_eq
    intro y
    have h1 : a' F ⬝ᵥ g (c (B 0) • y) = _ := (he F).2 (c (B 0) • y)
    rw [hg (B 0), smul_smul, inv_mul_cancel₀ (hc (B 0)).1, one_smul, dotProduct_smul, smul_eq_mul, ← mul_assoc] at h1
    have h2 : c (B 0) = (e F)⁻¹ := hconst (.inl (B 0)) (.inr F)
    rw [h1, h2, mul_inv_cancel₀ (he F).1, one_mul]
  rw [hzp, toC_base, hx', ha']

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.near_real_solutions
#print axioms UniquePolytopes.Text.equivalent_point_eq
