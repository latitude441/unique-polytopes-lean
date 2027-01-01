/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagInequality.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Section 2: the facts (F1), (F2), (F3).

HAND PROOF. (F1) A dependence of three vertex vectors with a factor that is not 0 puts one of the three vertices on the line through the two others, but no line contains
three vertices. (F2) By (F1) the span of the three vertices has dimension 3 and it is in both kernels. There is a vertex on the first facet that is not on the second one, and
a vertex that is not on the first. So the common kernel has dimension at most 3. (F3) If `aψ_p + bψ_q = cψ_r` with `a, b ≥ 0`, `c > 0`, then the vertices of the facet `r` are
on facet `p` or on facet `q` (the one with a positive factor), so two facets are equal. If all factors of a relation have the same sign, then all factors are 0, because each
form is positive at some vertex. In each other sign pattern of three factors, the relation or its negative has exactly one negative factor; this is the first case.

FIDELITY. Printed: "(F1) Three different vertices of a polytope are linearly independent, because no line contains three vertices. (F2) Let $\psi,\psi'$ be the forms of two
different facets, and let $x,y,z$ be three different vertices on both facets. Then $\ker\psi\cap\ker\psi'=\langle x,y,z\rangle$, because both sides have dimension $3$. So
$\langle x,y,z\rangle$ contains every common vertex of the two facets. (F3) The forms $\psi_1,\psi_2,\psi_3$ of three different facets are linearly independent."
Lean: `fact_F1` (each dimension), `fact_F2` (dimension 4, both sentences), `fact_F3` (each dimension). A vertex is the vector `(1, v i)`, as in the paper. `IsFormOf` is the
printed definition of the form of a facet: 0 on the facet and positive at all other vertices. A facet is a face whose vertex vectors span dimension `d`. As printed.

Fidelity (verdict of a reader who did not write the file): `fact_F1` STRONGER (every dimension `d`); `fact_F2` SAME (that the dimension is 3 follows with `fact_F1`); `fact_F3` STRONGER (every dimension `d`).
-/

namespace UniquePolytopes.Text
open Module PT4Fin
open PU6 (IsPolytope)
variable {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ}

/-- `ψ` is the form of the facet `F`: it is `0` on the facet and positive at all other vertices -/
def IsFormOf (v : ι → Fin d → ℝ) (F : Fct v) (ψ : Dual ℝ (Eh d)) : Prop := ∀ i, (i ∈ F.1 → ψ (1, v i) = 0) ∧ (i ∉ F.1 → 0 < ψ (1, v i))

/-- (F1) Three different vertices of a polytope are linearly independent. -/
theorem fact_F1 (hv : IsPolytope v) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    LinearIndependent ℝ ![((1, v i) : Eh d), (1, v j), (1, v k)] := by
  have e : ∀ {a b c : ι}, a ≠ b → c ≠ a → c ≠ b → ∀ s t r : ℝ, s • ((1, v a) : Eh d) + t • ((1, v b) : Eh d) + r • ((1, v c) : Eh d) = 0 → r = 0 := by
    intro a b c hab hca hcb s t r h
    by_contra hr
    refine no_three v hv.2 a b c hab hca hcb (-(s / r)) (-(t / r)) ?_
    have h1 : r • ((1, v c) : Eh d) = (-s) • ((1, v a) : Eh d) + (-t) • ((1, v b) : Eh d) := by
      rw [neg_smul, neg_smul, ← sub_eq_zero]; rw [← h]; abel
    have h2 : ((1, v c) : Eh d) = r⁻¹ • (r • ((1, v c) : Eh d)) := by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    show ((1, v c) : Eh d) = -(s / r) • ((1, v a) : Eh d) + -(t / r) • ((1, v b) : Eh d)
    rw [h2, h1, smul_add, smul_smul, smul_smul]
    congr 2 <;> field_simp
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have h2 := e hij hik.symm hjk.symm _ _ _ hg
  have h1 := e hik hij.symm hjk (g 0) (g 2) (g 1) (by rw [← hg]; abel)
  have h0 := e hjk hij hik (g 1) (g 2) (g 0) (by rw [← hg]; abel)
  intro l; fin_cases l
  exacts [h0, h1, h2]

omit [Fintype ι] in
theorem facet_eq (hv : IsPolytope v) {F G : Fct v} (h : F.1 ⊆ G.1) : F = G := by
  have hs := span_of_affine v hv.1
  rcases (Fct.isFacet v hs F).2.2 G.1 G.2.1 h with h1 | h1
  · exact Subtype.ext h1.symm
  · exact absurd h1 (G.ne_univ v hs)

omit [Fintype ι] in
theorem off (hv : IsPolytope v) (F : Fct v) : ∃ i, i ∉ F.1 := by
  by_contra hc
  push Not at hc
  exact F.ne_univ v (span_of_affine v hv.1) (Set.eq_univ_of_forall hc)

omit [Fintype ι] in
theorem form_le (F : Fct v) {ψ : Dual ℝ (Eh d)} (h : IsFormOf v F ψ) : Submodule.span ℝ (hom v '' F.1) ≤ LinearMap.ker ψ :=
  fun y hy => zero_on_span v F.1 ψ (fun i hi => (h i).1 hi) y hy

/-- (F2) The common kernel of the forms of two different facets of a 4-polytope is spanned by any three common vertices, and it contains each common vertex. -/
theorem fact_F2 {v : ι → Fin 4 → ℝ} (hv : IsPolytope v) {F G : Fct v} (hFG : F ≠ G) {ψ ψ' : Dual ℝ (Eh 4)} (h : IsFormOf v F ψ) (h' : IsFormOf v G ψ') {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : i ∈ F.1 ∧ i ∈ G.1) (hj : j ∈ F.1 ∧ j ∈ G.1) (hk : k ∈ F.1 ∧ k ∈ G.1) :
    LinearMap.ker ψ ⊓ LinearMap.ker ψ' = Submodule.span ℝ {((1, v i) : Eh 4), (1, v j), (1, v k)} ∧
      ∀ l, l ∈ F.1 → l ∈ G.1 → ((1, v l) : Eh 4) ∈ Submodule.span ℝ {((1, v i) : Eh 4), (1, v j), (1, v k)} := by
  have key : LinearMap.ker ψ ⊓ LinearMap.ker ψ' = Submodule.span ℝ {((1, v i) : Eh 4), (1, v j), (1, v k)} := by
    symm
    have hle : Submodule.span ℝ {((1, v i) : Eh 4), (1, v j), (1, v k)} ≤ LinearMap.ker ψ ⊓ LinearMap.ker ψ' := by
      rw [Submodule.span_le]
      rintro _ (rfl | rfl | rfl)
      exacts [⟨(h i).1 hi.1, (h' i).1 hi.2⟩, ⟨(h j).1 hj.1, (h' j).1 hj.2⟩, ⟨(h k).1 hk.1, (h' k).1 hk.2⟩]
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have h3 : finrank ℝ (Submodule.span ℝ {((1, v i) : Eh 4), (1, v j), (1, v k)}) = 3 := by
      have := finrank_span_eq_card (fact_F1 hv hij hik hjk)
      rwa [Fintype.card_fin, show Set.range ![((1, v i) : Eh 4), (1, v j), (1, v k)] = {((1, v i) : Eh 4), (1, v j), (1, v k)} by
        rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]; rfl] at this
    obtain ⟨l, hl, hl'⟩ : ∃ l, l ∈ F.1 ∧ l ∉ G.1 := by
      by_contra hc
      push Not at hc
      exact hFG (facet_eq hv hc)
    obtain ⟨u, hu⟩ := off hv F
    have a1 : LinearMap.ker ψ ⊓ LinearMap.ker ψ' < LinearMap.ker ψ :=
      lt_of_le_of_ne inf_le_left fun e => (h' l).2 hl' |>.ne' ((show ((1, v l) : Eh 4) ∈ LinearMap.ker ψ ⊓ LinearMap.ker ψ' by rw [e]; exact (h l).1 hl).2)
    have a2 : LinearMap.ker ψ < ⊤ := lt_top_iff_ne_top.2 fun e => ((h u).2 hu).ne' (LinearMap.mem_ker.1 (e ▸ Submodule.mem_top))
    have b1 := Submodule.finrank_lt_finrank_of_lt a1
    have b2 := Submodule.finrank_lt_finrank_of_lt a2
    rw [finrank_top, finrank_Eh] at b2
    exact le_trans (Nat.le_of_lt_succ (lt_of_lt_of_le b1 (Nat.le_of_lt_succ b2))) h3.ge
  exact ⟨key, fun l hl hl' => key ▸ ⟨(h l).1 hl, (h' l).1 hl'⟩⟩

omit [Fintype ι] in
/-- (F3) The forms of three different facets of a polytope are linearly independent. -/
theorem fact_F3 (hv : IsPolytope v) {F : Fin 3 → Fct v} (hF : Function.Injective F) {ψ : Fin 3 → Dual ℝ (Eh d)} (h : ∀ k, IsFormOf v (F k) (ψ k)) : LinearIndependent ℝ ψ := by
  have nn : ∀ k i, 0 ≤ ψ k (1, v i) := fun k i => by
    by_cases hi : i ∈ (F k).1
    · exact ((h k i).1 hi).ge
    · exact ((h k i).2 hi).le
  have mem : ∀ k i, ψ k (1, v i) = 0 → i ∈ (F k).1 := fun k i h0 => by
    by_contra hc; exact ((h k i).2 hc).ne' h0
  -- one form is no combination of the two others with factors that are not negative
  have A : ∀ p q r : Fin 3, p ≠ r → q ≠ r → ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 < c → (∀ i, a * ψ p (1, v i) + b * ψ q (1, v i) = c * ψ r (1, v i)) → False := by
    intro p q r hpr hqr a b c ha hb hc hab
    have z : ∀ i ∈ (F r).1, a * ψ p (1, v i) = 0 ∧ b * ψ q (1, v i) = 0 := fun i hi => by
      have h1 := hab i
      rw [(h r i).1 hi, mul_zero] at h1
      have h2 := mul_nonneg ha (nn p i)
      have h3 := mul_nonneg hb (nn q i)
      constructor <;> linarith
    rcases ha.eq_or_lt with ha' | ha'
    · rcases hb.eq_or_lt with hb' | hb'
      · obtain ⟨i, hi⟩ := off hv (F r)
        have h1 := hab i
        rw [← ha', ← hb'] at h1
        have := mul_pos hc ((h r i).2 hi)
        linarith
      · exact hqr (hF (facet_eq hv fun i hi => mem q i ((mul_eq_zero.1 (z i hi).2).resolve_left hb'.ne')).symm)
    · exact hpr (hF (facet_eq hv fun i hi => mem p i ((mul_eq_zero.1 (z i hi).1).resolve_left ha'.ne')).symm)
  -- not all factors have the same sign
  have D : ∀ a : Fin 3 → ℝ, (∀ k, 0 ≤ a k) → (∀ i, ∑ k, a k * ψ k (1, v i) = 0) → ∀ k, a k = 0 := by
    intro a ha hs k
    obtain ⟨i, hi⟩ := off hv (F k)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (ha k) (nn k i)).1 (hs i) k (Finset.mem_univ k)
    exact (mul_eq_zero.1 h1).resolve_right ((h k i).2 hi).ne'
  have P : ∀ a : Fin 3 → ℝ, (∀ i, ∑ k, a k * ψ k (1, v i) = 0) → (∃ r, a r < 0 ∧ ∀ k, k ≠ r → 0 ≤ a k) → False := by
    rintro a hs ⟨r, hr, hk⟩
    obtain ⟨p, q, hp, hq, hall⟩ : ∃ p q : Fin 3, p ≠ r ∧ q ≠ r ∧ ∀ f : Fin 3 → ℝ, ∑ k, f k = f p + f q + f r := by
      fin_cases r
      · exact ⟨1, 2, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; simp only [Fin.zero_eta]; ring⟩
      · exact ⟨0, 2, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; simp only [Fin.mk_one]; ring⟩
      · exact ⟨0, 1, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; rfl⟩
    refine A p q r hp hq (a p) (a q) (-a r) (hk p hp) (hk q hq) (by linarith) fun i => ?_
    have := hs i
    rw [hall fun k => a k * ψ k (1, v i)] at this
    linarith
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hs : ∀ i, ∑ k, a k * ψ k (1, v i) = 0 := fun i => by
    have := LinearMap.congr_fun ha (1, v i)
    simpa [LinearMap.sum_apply] using this
  have hs' : ∀ i, ∑ k, (-a k) * ψ k (1, v i) = 0 := fun i => by
    simp only [neg_mul, Finset.sum_neg_distrib, hs i, neg_zero]
  have split : (∀ k, 0 ≤ a k) ∨ (∀ k, 0 ≤ -a k) ∨ (∃ r, a r < 0 ∧ ∀ k, k ≠ r → 0 ≤ a k) ∨ ∃ r, -a r < 0 ∧ ∀ k, k ≠ r → 0 ≤ -a k := by
    rcases le_or_gt 0 (a 0) with h0 | h0 <;> rcases le_or_gt 0 (a 1) with h1 | h1 <;> rcases le_or_gt 0 (a 2) with h2 | h2
    · exact .inl fun k => by fin_cases k <;> assumption
    · exact .inr (.inr (.inl ⟨2, h2, fun k hk => by fin_cases k <;> first | assumption | exact absurd rfl hk⟩))
    · exact .inr (.inr (.inl ⟨1, h1, fun k hk => by fin_cases k <;> first | assumption | exact absurd rfl hk⟩))
    · by_cases h3 : a 0 = 0
      · exact .inr (.inl fun k => by fin_cases k <;> simp <;> linarith)
      · have : 0 < a 0 := lt_of_le_of_ne h0 (Ne.symm h3)
        exact .inr (.inr (.inr ⟨0, by linarith, fun k hk => by fin_cases k <;> first | exact absurd rfl hk | (simp; linarith)⟩))
    · exact .inr (.inr (.inl ⟨0, h0, fun k hk => by fin_cases k <;> first | assumption | exact absurd rfl hk⟩))
    · by_cases h3 : a 1 = 0
      · exact .inr (.inl fun k => by fin_cases k <;> simp <;> linarith)
      · have : 0 < a 1 := lt_of_le_of_ne h1 (Ne.symm h3)
        exact .inr (.inr (.inr ⟨1, by linarith, fun k hk => by fin_cases k <;> first | exact absurd rfl hk | (simp; linarith)⟩))
    · by_cases h3 : a 2 = 0
      · exact .inr (.inl fun k => by fin_cases k <;> simp <;> linarith)
      · have : 0 < a 2 := lt_of_le_of_ne h2 (Ne.symm h3)
        exact .inr (.inr (.inr ⟨2, by linarith, fun k hk => by fin_cases k <;> first | exact absurd rfl hk | (simp; linarith)⟩))
    · exact .inr (.inl fun k => by fin_cases k <;> simp <;> linarith)
  rcases split with h1 | h1 | h1 | h1
  · exact D a h1 hs
  · intro k; have := D (fun k => -a k) h1 hs' k; simpa using this
  · exact (P a hs h1).elim
  · exact (P (fun k => -a k) hs' h1).elim

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.fact_F1
#print axioms UniquePolytopes.Text.fact_F2
#print axioms UniquePolytopes.Text.fact_F3
