/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.DefinitionsAgree
public import UniquePolytopes.Remarks.SlackNotRadical
public import UniquePolytopes.Remarks.LabelledForm
public import Library.ComplexSolutions.NotToric

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The definitions in their usual form

The definitions of `Challenge.lean` and of `Remarks/SlackNotRadical.lean` are made for lists of vertices. This file proves that they say the same as the usual definitions for convex hulls and ideals.

HAND PROOF. The proofs are in the comments of the theorems.

STATEMENTS.
* `projIso_iff` : a bijection of the vertices is a projective isomorphism (`IsProjIso`) if and only if it is induced by a projective map that is defined at all points of the first polytope and takes it onto the second one.
* `combEquiv_iff` : two polytopes are combinatorially equivalent (`CombEquiv`) if and only if the lattices of the exposed faces of their convex hulls are isomorphic.
* `slack_iff_pow` : the slack ideal of Proposition 12.25, defined with some monomial, is the saturation by the product of all unknowns. This is for each commutative ring.
* `slack_agree` : the slack ideal of Proposition 12.9 and that of Proposition 12.25 are the same ideal over `ℂ`, up to the names of the facets.
* `slack_infinitely_many` : for each `m ≥ 2` there are infinitely many types of projectively unique 4-polytopes with rational vertices for which some complex polynomial has its `m`-th power in the slack ideal, but not its `(m-1)`-th power; their slack ideals over `ℂ` are not radical.

FIDELITY. `projIso_iff` compares with the definition of a projective map in Section 2: "a map that is induced by a linear bijection of ℝ^(d+1) and is defined at all points of P". `combEquiv_iff` compares with "their face lattices are isomorphic". The list of the
vertices must be finite, and the empty face and the whole polytope are faces. `slack_infinitely_many` has the last sentence of Proposition 12.25 as printed, with "infinitely many types" as in `InfinitelyManyTypes`. No published theorem is a hypothesis.
A separate reader read the statements, without comments and proofs, and compared them with the print: `projIso_iff`, `combEquiv_iff` and `slack_agree` SAME, `slack_iff_pow` STRONGER, `slack_infinitely_many` SAME as the statement in Section 1. -/

open MvPolynomial UniquePolytopes.Challenge

namespace UniquePolytopes.UsualForms

/-! ## Projective maps -/

/-- The projective map of a linear bijection `g` of `ℝ × ℝ^d`: the point `x` goes to the second part of `g (1, x)`, divided by the first part. -/
noncomputable def pm {d : ℕ} (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (x : Fin d → ℝ) : Fin d → ℝ := (g (1, x)).1⁻¹ • (g (1, x)).2

/-- `g (1, ·)` keeps affine combinations of two points. -/
theorem lift_comb {d : ℕ} (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (x y : Fin d → ℝ) {a b : ℝ} (h : a + b = 1) : g (1, a • x + b • y) = a • g (1, x) + b • g (1, y) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext1
  · simp [h]
  · simp

/-- If `g` carries each `(1, v_i)` to a positive multiple of `(1, w_σ(i))`, then the first part of `g (1, x)` is positive at each point of the hull of `v`, and the projective map takes this hull into the hull of `w`. HAND PROOF. The points x with the two properties form a convex set that contains each v_i. -/
theorem hull_sub {ι κ : Type} {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} {σ : ι ≃ κ} (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : ι → ℝ)
    (h : ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : (ℝ × (Fin d → ℝ)))) : ∀ x ∈ convexHull ℝ (Set.range v), 0 < (g (1, x)).1 ∧ pm g x ∈ convexHull ℝ (Set.range w) := by
  have hc : Convex ℝ {x : Fin d → ℝ | 0 < (g (1, x)).1 ∧ pm g x ∈ convexHull ℝ (Set.range w)} := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
    have e := lift_comb g x y hab
    have e1 : (g (1, a • x + b • y)).1 = a * (g (1, x)).1 + b * (g (1, y)).1 := by rw [e]; simp
    have e2 : (g (1, a • x + b • y)).2 = a • (g (1, x)).2 + b • (g (1, y)).2 := by rw [e]; simp
    have pos : 0 < a * (g (1, x)).1 + b * (g (1, y)).1 := by
      rcases ha.eq_or_lt with h0 | h0
      · have : b = 1 := by linarith
        rw [← h0, this]; linarith
      · have := mul_pos h0 hx; have := mul_nonneg hb hy.le; linarith
    refine ⟨by rw [e1]; exact pos, ?_⟩
    have e3 : pm g (a • x + b • y) = (a * (g (1, x)).1 / (a * (g (1, x)).1 + b * (g (1, y)).1)) • pm g x + (b * (g (1, y)).1 / (a * (g (1, x)).1 + b * (g (1, y)).1)) • pm g y := by
      unfold pm
      rw [e1, e2]
      ext j
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have := hx.ne'; have := hy.ne'; have := pos.ne'
      field_simp
    rw [e3]
    refine convex_convexHull ℝ _ hx' hy' (div_nonneg (mul_nonneg ha hx.le) pos.le) (div_nonneg (mul_nonneg hb hy.le) pos.le) ?_
    rw [← add_div, div_self pos.ne']
  intro x hx
  refine convexHull_min ?_ hc hx
  rintro _ ⟨i, rfl⟩
  have h1 : (g (1, v i)).1 = k i := by rw [(h i).2]; simp
  have h2 : pm g (v i) = w (σ i) := by unfold pm; rw [h1, (h i).2]; simp [smul_smul, (h i).1.ne']
  exact ⟨by rw [h1]; exact (h i).1, by rw [h2]; exact subset_convexHull ℝ _ ⟨_, rfl⟩⟩

/-- `IsProjIso` is the printed notion: there is a linear bijection of `ℝ^(d+1)` whose projective map is defined at all points of the hull P of `v`, takes P onto the hull of `w`, and takes each vertex `v_i` to `w_σ(i)`. HAND PROOF. If all factors are positive, use `hull_sub` for `g` and for its inverse. Conversely the first part of `g (1, x)` has no zero on the connected set P, so it has one sign at all vertices. If the sign is negative, take `-g`. -/
theorem projIso_iff {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) : IsProjIso v w σ ↔
    ∃ g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ)), (∀ x ∈ convexHull ℝ (Set.range v), (g (1, x)).1 ≠ 0) ∧ pm g '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w) ∧ ∀ i, pm g (v i) = w (σ i) := by
  constructor
  · intro H
    have H' := UniquePolytopes.Text.proj_symm H
    obtain ⟨g, k, h⟩ := H
    have hv : ∀ i, pm g (v i) = w (σ i) := fun i => by
      have h1 : (g (1, v i)).1 = k i := by rw [(h i).2]; simp
      unfold pm; rw [h1, (h i).2]; simp [smul_smul, (h i).1.ne']
    refine ⟨g, fun x hx => (hull_sub g k h x hx).1.ne', Set.Subset.antisymm ?_ ?_, hv⟩
    · rintro _ ⟨x, hx, rfl⟩; exact (hull_sub g k h x hx).2
    · intro y hy
      have hs : ∀ j, 0 < (k (σ.symm j))⁻¹ ∧ g.symm (1, w j) = (k (σ.symm j))⁻¹ • ((1, v (σ.symm j)) : (ℝ × (Fin d → ℝ))) := fun j => by
        refine ⟨inv_pos.2 (h _).1, ?_⟩
        have h1 := (h (σ.symm j)).2
        rw [Equiv.apply_symm_apply] at h1
        rw [LinearEquiv.symm_apply_eq, map_smul, h1, smul_smul, inv_mul_cancel₀ (h _).1.ne', one_smul]
      obtain ⟨p, q⟩ := hull_sub (σ := σ.symm) g.symm _ hs y hy
      refine ⟨_, q, ?_⟩
      have e : ((1, pm g.symm y) : (ℝ × (Fin d → ℝ))) = (g.symm (1, y)).1⁻¹ • g.symm (1, y) := by
        ext1
        · simp [p.ne']
        · rfl
      unfold pm at e ⊢
      rw [e, map_smul, LinearEquiv.apply_symm_apply]
      simp [smul_smul, p.ne']
  · rintro ⟨g, h1, -, h2⟩
    have hm : ∀ i, v i ∈ convexHull ℝ (Set.range v) := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
    have e : ∀ i, g (1, v i) = (g (1, v i)).1 • ((1, w (σ i)) : (ℝ × (Fin d → ℝ))) := fun i => by
      rw [← h2 i]; unfold pm
      ext1
      · simp
      · simp [smul_smul, h1 _ (hm i)]
    by_cases hp : ∀ i, 0 < (g (1, v i)).1
    · exact ⟨g, fun i => (g (1, v i)).1, fun i => ⟨hp i, e i⟩⟩
    · push Not at hp
      obtain ⟨i, hi⟩ := hp
      have hi' : (g (1, v i)).1 < 0 := lt_of_le_of_ne hi (h1 _ (hm i))
      have hn : ∀ j, (g (1, v j)).1 < 0 := fun j => by
        by_contra hj
        have hj' : 0 < (g (1, v j)).1 := lt_of_le_of_ne (not_lt.1 hj) (h1 _ (hm j)).symm
        set A := (g (1, v i)).1 with hA
        set B := (g (1, v j)).1 with hB
        have hs : 0 < B - A := by linarith
        have hab : B / (B - A) + (-A) / (B - A) = 1 := by rw [← add_div, ← sub_eq_add_neg, div_self hs.ne']
        refine h1 _ (convex_convexHull ℝ _ (hm i) (hm j) (div_nonneg hj'.le hs.le) (div_nonneg (by linarith) hs.le) hab) ?_
        rw [lift_comb g _ _ hab]
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ← hA, ← hB]
        ring
      refine ⟨g.trans (LinearEquiv.neg ℝ), fun j => -(g (1, v j)).1, fun j => ⟨by linarith [hn j], ?_⟩⟩
      rw [neg_smul, ← e j]; rfl

/-! ## The combinatorial type -/

/-- Two polytopes are combinatorially equivalent in the sense of `CombEquiv` if and only if the lattices of the exposed faces of their convex hulls are isomorphic as ordered sets. HAND PROOF. A face is determined by its set of vertices, so the faces as sets of names and the exposed faces of the hull are isomorphic ordered sets. An isomorphism of the face lattices maps vertices to vertices, so it comes from a bijection of the names. -/
theorem combEquiv_iff {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} (hv : IsPolytope v) (hw : IsPolytope w) :
    CombEquiv v w ↔ Nonempty ({F : Set (Fin d → ℝ) // IsExposed ℝ (convexHull ℝ (Set.range v)) F} ≃o {F : Set (Fin d → ℝ) // IsExposed ℝ (convexHull ℝ (Set.range w)) F}) := by
  constructor
  · rintro ⟨σ, h⟩
    let e : {Z : Set ι // PU8.IsFace v Z} ≃o {Z : Set κ // PU8.IsFace w Z} :=
      { toFun := fun Z => ⟨σ '' Z.1, (h Z.1).1 Z.2⟩
        invFun := fun Z => ⟨σ.symm '' Z.1, (h _).2 (by have := Z.2; rw [← Set.image_comp]; simp only [Equiv.self_comp_symm, Set.image_id]; exact this)⟩
        left_inv := fun Z => Subtype.ext (by simp [← Set.image_comp])
        right_inv := fun Z => Subtype.ext (by simp [← Set.image_comp])
        map_rel_iff' := fun {A B} => Set.image_subset_image_iff σ.injective }
    exact ⟨((PU8.Lib.faceIso v hv.2).symm.trans e).trans (PU8.Lib.faceIso w hw.2)⟩
  · rintro ⟨E⟩
    obtain ⟨σ, hσ, -⟩ := PU8.Lib.perm_of_iso hv.2 hw.2 (((PU8.Lib.faceIso v hv.2).trans E).trans (PU8.Lib.faceIso w hw.2).symm)
    exact ⟨σ, hσ⟩

/-! ## Slack ideals -/

/-- A polynomial is in the slack ideal of Proposition 12.25 if and only if its product with a power of the product of all unknowns is in the ideal of the minors. HAND PROOF. A monomial with the exponents s_p divides the power with the exponent k = Σ s_p of the product of all unknowns. Conversely this power is itself a monomial. -/
theorem slack_iff_pow (K : Type*) [CommRing K] {V : Type} [Finite V] {d : ℕ} (v : V → Fin d → ℝ) (f : MvPolynomial (PT4.Slk.Pr v) K) :
    f ∈ PT4.Slk.slackIdeal K v ↔ ∃ k : ℕ, (∏ᶠ p : PT4.Slk.Pr v, (X p : MvPolynomial (PT4.Slk.Pr v) K)) ^ k * f ∈ PT4.Slk.minorIdeal K v := by
  classical
  have := Fintype.ofFinite (PT4.Slk.Pr v)
  have e : ∀ k : ℕ, (∏ᶠ p : PT4.Slk.Pr v, (X p : MvPolynomial (PT4.Slk.Pr v) K)) ^ k = monomial (Finsupp.equivFunOnFinite.symm fun _ => k) 1 := by
    intro k
    rw [finprod_eq_prod_of_fintype, ← Finset.prod_pow, monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨∑ p, s p, ?_⟩
    rw [e]
    have h : (Finsupp.equivFunOnFinite.symm fun _ => ∑ p, s p : PT4.Slk.Pr v →₀ ℕ) = (Finsupp.equivFunOnFinite.symm fun q => (∑ p, s p) - s q) + s := by
      ext q
      have : s q ≤ ∑ p, s p := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
      simp only [Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
      omega
    rw [h, ← one_mul (1 : K), ← monomial_mul_monomial, mul_assoc]
    exact Ideal.mul_mem_left _ _ hs
  · rintro ⟨k, hk⟩
    exact ⟨_, by rw [e] at hk; exact hk⟩

/-- The two lists of unknowns, one with the facets as faces of dimension d - 1 and one with the facets as maximal proper faces, correspond to each other: the pair of a facet and a vertex stays the same. -/
def pairs {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) : PL.F2.NI v ≃ PT4.Slk.Pr v where
  toFun p := ⟨(⟨p.1.1.1, (PT4Fin.isFacet_iff v hv _).2 p.1.1.2⟩, p.1.2), p.2⟩
  invFun p := ⟨(⟨p.1.1.1, (PT4Fin.isFacet_iff v hv _).1 p.1.1.2⟩, p.1.2), p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The renaming of the unknowns by `pairs` maps the first ideal of the minors to the second one. HAND PROOF. It maps each entry of the first matrix to the entry of the second one, and so each minor to the same minor. -/
theorem minors_agree {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) :
    (PL.F2.minorIdeal v).map (rename (pairs hv) : MvPolynomial (PL.F2.NI v) ℂ →ₐ[ℂ] _) = PT4.Slk.minorIdeal ℂ v := by
  classical
  rw [PL.F2.minorIdeal, PT4.Slk.minorIdeal, Ideal.map_span]
  congr 1
  have key : ∀ (F : PT4Fin.Fct v) (i : V), rename (pairs hv) (PL.F2.symSlack v F i) = PT4.Slk.slackMatrix ℂ v ⟨F.1, (PT4Fin.isFacet_iff v hv _).2 F.2⟩ i := by
    intro F i
    unfold PL.F2.symSlack PT4.Slk.slackMatrix
    by_cases h : i ∈ F.1
    · simp [h]
    · simp [h, pairs]
  ext g
  constructor
  · rintro ⟨_, ⟨r, c, rfl⟩, rfl⟩
    refine ⟨fun k => ⟨(r k).1, (PT4Fin.isFacet_iff v hv _).2 (r k).2⟩, c, ?_⟩
    show rename (pairs hv) _ = _
    rw [AlgHom.map_det]
    congr 1
    ext1 a b
    exact key _ _
  · rintro ⟨r, c, rfl⟩
    refine ⟨_, ⟨fun k => ⟨(r k).1, (PT4Fin.isFacet_iff v hv _).1 (r k).2⟩, c, rfl⟩, ?_⟩
    show rename (pairs hv) _ = _
    rw [AlgHom.map_det]
    congr 1
    ext1 a b
    exact key _ _

/-- The slack ideal of Proposition 12.9 and that of Proposition 12.25, over ℂ, are the same up to the names of the facets. HAND PROOF. `slack_iff_pow` and `minors_agree`: the renaming is a bijection, and it maps the product of all unknowns to the product of all unknowns. -/
theorem slack_agree {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (f : MvPolynomial (PL.F2.NI v) ℂ) :
    f ∈ PL.F2.slackIdeal v ↔ rename (pairs hv) f ∈ PT4.Slk.slackIdeal ℂ v := by
  classical
  have := Fintype.ofFinite (PL.F2.NI v)
  have := Fintype.ofFinite (PT4.Slk.Pr v)
  rw [slack_iff_pow]
  refine exists_congr fun k => ?_
  have e : (∏ᶠ p : PT4.Slk.Pr v, (X p : MvPolynomial (PT4.Slk.Pr v) ℂ)) = rename (pairs hv) (∏ᶠ p : PL.F2.NI v, (X p : MvPolynomial (PL.F2.NI v) ℂ)) := by
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, map_prod]
    simp only [rename_X]
    exact (Equiv.prod_comp (pairs hv) fun p => (X p : MvPolynomial (PT4.Slk.Pr v) ℂ)).symm
  rw [e, ← map_pow, ← map_mul, ← minors_agree hv]
  constructor
  · exact fun h => Ideal.mem_map_of_mem _ h
  · intro h
    obtain ⟨g, hg, h2⟩ := (Ideal.mem_map_iff_of_surjective (rename (pairs hv) : MvPolynomial (PL.F2.NI v) ℂ →ₐ[ℂ] _) (rename_surjective _ (pairs hv).surjective)).1 h
    rwa [rename_injective _ (pairs hv).injective h2] at hg

/-- Proposition 12.25 over ℂ in one statement: the power h^m is in the slack ideal and h^(m-1) is not, and so the ideal is not radical. HAND PROOF. This is `slack_nilpotent` for the field ℂ; in a radical ideal h^m would give h. -/
theorem slack_printed (m : ℕ) (hm : 2 ≤ m) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ ProjectivelyUnique v ∧
    (∀ i k, ∃ q : ℚ, v i k = q) ∧ (∃ h : MvPolynomial (PT4.Slk.Pr v) ℂ, h ^ m ∈ PT4.Slk.slackIdeal ℂ v ∧ h ^ (m - 1) ∉ PT4.Slk.slackIdeal ℂ v) ∧ ¬ (PT4.Slk.slackIdeal ℂ v).IsRadical := by
  obtain ⟨V, fV, v, h1, h2, h3, h4, h, hh⟩ := PT4.Slk.slack_nilpotent.{0} m hm N
  refine ⟨V, fV, v, h1, h2, h3, h4, ⟨_, hh ℂ⟩, fun hr => (hh ℂ).2 ?_⟩
  exact Ideal.pow_mem_of_mem _ (hr ⟨m, (hh ℂ).1⟩) _ (by omega)

/-- If there are polytopes with a property and with more than N vertices for each N, then there are infinitely many types with the property. HAND PROOF. Choose them one after the other, each with more vertices than the one before. Polytopes of one type have the same number of vertices. -/
theorem infinite_of_card {d : ℕ} (P : ∀ {ι : Type}, (ι → Fin d → ℝ) → Prop)
    (h : ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ P v) : InfinitelyManyTypes (d := d) fun v => P v := by
  choose V fV v h1 h2 h3 using h
  let s : ℕ → ℕ := fun t => Nat.rec 0 (fun _ n => Fintype.card (V n)) t
  have hs : ∀ t, s t < Fintype.card (V (s t)) := fun t => h1 _
  have mono : StrictMono s := strictMono_nat_of_lt_succ fun t => hs t
  have inj : ∀ a b, a < b → Fintype.card (V (s a)) ≠ Fintype.card (V (s b)) := fun a b hab => by
    have h4 : s (a + 1) ≤ s b := mono.monotone hab
    have h5 : s (a + 1) = Fintype.card (V (s a)) := rfl
    have := hs b
    omega
  refine ⟨fun t => V (s t), fun t => fV _, fun t => v (s t), fun t => ⟨h2 _, h3 _⟩, fun a b hab hc => ?_⟩
  obtain ⟨σ, -⟩ := hc
  rcases lt_or_gt_of_ne hab with h | h
  · exact inj a b h (Fintype.card_congr σ)
  · exact inj b a h (Fintype.card_congr σ).symm

/-- **The last sentence of Proposition 12.25, as printed, for each m ≥ 2.** There are infinitely many types of projectively unique 4-polytopes with rational vertices for which some complex polynomial h has h^m in the slack ideal but not h^(m-1), and whose slack ideal over ℂ is not radical. HAND PROOF. `slack_printed` and `infinite_of_card`. -/
theorem slack_infinitely_many (m : ℕ) (hm : 2 ≤ m) : InfinitelyManyTypes (d := 4) fun {ι} v => ProjectivelyUnique v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
    (∃ h : MvPolynomial (PT4.Slk.Pr v) ℂ, h ^ m ∈ PT4.Slk.slackIdeal ℂ v ∧ h ^ (m - 1) ∉ PT4.Slk.slackIdeal ℂ v) ∧ ¬ (PT4.Slk.slackIdeal ℂ v).IsRadical :=
  infinite_of_card (d := 4) (fun {ι} v => ProjectivelyUnique v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
    (∃ h : MvPolynomial (PT4.Slk.Pr v) ℂ, h ^ m ∈ PT4.Slk.slackIdeal ℂ v ∧ h ^ (m - 1) ∉ PT4.Slk.slackIdeal ℂ v) ∧ ¬ (PT4.Slk.slackIdeal ℂ v).IsRadical)
    fun N => by
      obtain ⟨V, fV, v, h1, h2, h3⟩ := slack_printed m hm N
      exact ⟨V, fV, v, h1, h2, h3⟩

end UniquePolytopes.UsualForms
