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
# Section 7: "each face goes to a face" and the definition of projective uniqueness

HAND PROOF. Let `x_i` be vectors that span a space `E`, with a form that is positive at all of them. A valid form is a linear form that is non-negative at all `x_i`; its zero set is a face. Let `x'_i` be vectors in a space `E'` of the same dimension `D`, such that each face of the first
family is a face of the second one (`FaceMap`).
(1) `zero_of_cut`. Let finitely many valid forms `φ_f` cut out the cone of the vectors, and let `h` be valid. If `φ_f(x_k) = 0` for each `φ_f` that is 0 on the face of `h`, then `h(x_k) = 0`. Proof: let `c` be the sum of the vectors on the face of `h`. For a small `ε > 0` all `φ_f` are non-negative at
`c - ε x_k`. So `0 ≤ h(c - ε x_k) = -ε h(x_k)`.
(2) `rank_le`. The rank of a face does not become smaller in the second family. Induction on the rank: a face `Z` of rank `r + 1` has a facet `Z_0`, of rank `r`, and `Z_0` is again a face. In the second family the form of `Z_0` is 0 on `Z_0` and not on `Z`, so the rank of `Z` is larger than that of `Z_0`.
In particular the second family spans `E'`.
(3) `faces_back`: each face of the second family is a face of the first one. Induction on `D`. Let `φ_F` be forms of the facets `F` of the first family, and `φ'_F` the forms of the same faces in the second one. Claim: if all `φ'_F(y) ≥ 0`, then `g(y) ≥ 0` for each valid form `g` of the second family.
First let `φ'_F(y) = 0` for one `F`. By (2) the vectors `x'_i`, `i ∈ F`, span the kernel `W'` of `φ'_F`. A face of the face `F` is a face. So the induction hypothesis holds for the vectors of `F`: the two families have the same faces in `F`. Let `f` be the form of a facet `R` of `F` in the second family. Then `R` is a
face of the first family, and by (1) a facet `K` of the first family contains `R` and not `F`. On `W'` the forms `f` and `φ'_K` are 0 on the same hyperplane, so `f` is a non-negative multiple of `φ'_K`, and `f(y) ≥ 0`. So `y` satisfies the inequalities of all facets of `F`, and `g(y) ≥ 0`.
In general there are a vector `u` and facets `F`, `K` with `φ'_F(u) > 0` and `φ'_K(u) < 0`, if some facet is not empty. From `y` we go in the direction `u` and in the direction `-u` until one of the forms is 0. At both end points `g ≥ 0` by the first case, and `y` is between them. If all facets are empty, then `D = 1`, and all forms are multiples
of one form. This proves the claim. By (1) the face of `g` is the intersection of the facets `F` that contain it, so it is the zero set of a sum of forms `φ_F`.
(4) `hpu_iff`. Let `v_i` be the vertices of a `d`-polytope `P`, and `x_i = (1, v_i)`. Let `P` be projectively unique by the definition of the paper, and let `x'` satisfy the face condition. The form of the empty face is positive at all `x'_i`, so the `x'_i` are positive multiples of vectors `(1, w_i)` in `ℝ × ℝ^d`, in suitable coordinates. By (2) and because each vertex
is a face, the `w_i` are the vertices of a `d`-polytope. By (3) the two face lattices are the same. So a projective map carries `v_i` to `w_i`. Conversely an isomorphism of the face lattices satisfies the face condition.

FIDELITY. Printed (Section 2): "A d-polytope P is projectively unique if each isomorphism from the face lattice of P to the face lattice of a polytope Q is induced by a projective map from P onto Q." The theorems for Steps 1 to 4 of the proof of Proposition 7.1 use the property `HPU` of the vectors: each family of
vectors in a space of the same dimension for which each face of `P` is a face again is the image of the vectors under a linear bijection, up to positive factors. Lean (`hpu_iff`): for each `d`-polytope, in every dimension `d`, the two properties are equivalent. The polytope `Q` is a `d`-polytope in `ℝ^d`, as in the definition `ProjectivelyUnique` of the library. `same_faces` is the reason: if two families of the same dimension have the property that each face of the first is a face of the
second, then they have the same faces. No hypothesis.

Reader verdict (the Lean statements were read without the printed text, and then compared with it): `hpu_iff` SAME as the printed definition of projective uniqueness, on its right side; the face condition and the equivalence are not printed. `same_faces` DIFFERENT: the paper does not print this statement; it supports `hpu_iff`, and no printed clause is credited to it.
-/

namespace UniquePolytopes.FaceCondition

open Module Filter Topology
open PU6 (HPU IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)

variable {ι : Type} {E E' : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- each face of the family `x` is a face of the family `x'` -/
def FaceMap (x : ι → E) (x' : ι → E') : Prop :=
  ∀ H : Dual ℝ E, (∀ i, 0 ≤ H (x i)) → ∃ H' : Dual ℝ E', ∀ i, 0 ≤ H' (x' i) ∧ (H' (x' i) = 0 ↔ H (x i) = 0)

/-- (1) -/
theorem zero_of_cut [Fintype ι] {Φ : Type} [Finite Φ] {x : ι → E} (φ : Φ → Dual ℝ E) (hφ : ∀ f i, 0 ≤ φ f (x i)) {h : Dual ℝ E}
    (cut : ∀ y, (∀ f, 0 ≤ φ f y) → 0 ≤ h y) (h0 : ∀ i, 0 ≤ h (x i)) (k : ι) (hk : ∀ f, (∀ i, h (x i) = 0 → φ f (x i) = 0) → φ f (x k) = 0) : h (x k) = 0 := by
  classical
  let c : E := ∑ i ∈ Finset.univ.filter (fun i => h (x i) = 0), x i
  have hc : h c = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun i hi => (Finset.mem_filter.1 hi).2
  have ev : ∀ f, ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ φ f (c - ε • x k) := fun f => by
    have e : ∀ ε : ℝ, φ f (c - ε • x k) = φ f c - ε * φ f (x k) := fun ε => by rw [map_sub, map_smul, smul_eq_mul]
    have pc : 0 ≤ φ f c := by rw [map_sum]; exact Finset.sum_nonneg fun i _ => hφ f i
    rcases pc.eq_or_lt with h1 | h1
    · rw [map_sum] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hφ f i).1 h1.symm
      have h3 := hk f fun i hi => h2 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      exact Eventually.of_forall fun ε => by rw [e, h3, mul_zero, sub_zero]; exact pc
    · have t : Tendsto (fun ε : ℝ => φ f c - ε * φ f (x k)) (𝓝 0) (𝓝 (φ f c - 0 * φ f (x k))) := Continuous.tendsto (by fun_prop) 0
      rw [zero_mul, sub_zero] at t
      filter_upwards [(t.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h1)] with ε hε
      rw [e]; exact hε.le
  obtain ⟨ε, h1, h2⟩ := ((eventually_all.2 ev).and self_mem_nhdsWithin).exists
  have h3 := cut _ h1
  rw [map_sub, hc, map_smul, smul_eq_mul, zero_sub] at h3
  have h4 : (0 : ℝ) < ε := h2
  have := h0 k
  nlinarith [mul_nonneg h4.le this]

/-- two forms that are 0 on the same hyperplane -/
theorem multiple [FiniteDimensional ℝ E] {W : Submodule ℝ E} (hW : finrank ℝ W + 1 = finrank ℝ E) {ψ f : Dual ℝ E} (h1 : ∀ y ∈ W, ψ y = 0) (h2 : ∀ y ∈ W, f y = 0) {z : E}
    (hz : 0 < ψ z) (hf : 0 ≤ f z) : ∃ c : ℝ, 0 ≤ c ∧ f = c • ψ := by
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have b : finrank ℝ W.dualAnnihilator = 1 := by omega
  let ψ' : W.dualAnnihilator := ⟨ψ, (Submodule.mem_dualAnnihilator ψ).2 h1⟩
  let f' : W.dualAnnihilator := ⟨f, (Submodule.mem_dualAnnihilator f).2 h2⟩
  have n : ψ' ≠ 0 := fun h => by
    have : ψ = 0 := congrArg Subtype.val h
    rw [this] at hz; exact lt_irrefl _ hz
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ψ' n).1 b f'
  have e : f = c • ψ := (congrArg Subtype.val hc).symm
  refine ⟨c, ?_, e⟩
  rw [e, LinearMap.smul_apply, smul_eq_mul] at hf
  exact nonneg_of_mul_nonneg_left hf hz

/-- a face of a face is a face -/
theorem face_face [Finite ι] (x : ι → E) (H g : Dual ℝ E) (hH : ∀ i, 0 ≤ H (x i)) (hg : ∀ i, H (x i) = 0 → 0 ≤ g (x i)) :
    ∃ G : Dual ℝ E, ∀ i, 0 ≤ G (x i) ∧ (G (x i) = 0 ↔ H (x i) = 0 ∧ g (x i) = 0) := by
  have ev : ∀ i, ∀ᶠ M : ℝ in atTop, 0 ≤ (g + M • H) (x i) ∧ ((g + M • H) (x i) = 0 ↔ H (x i) = 0 ∧ g (x i) = 0) := fun i => by
    have e : ∀ M : ℝ, (g + M • H) (x i) = g (x i) + M * H (x i) := fun M => rfl
    rcases (hH i).eq_or_lt with h | h
    · refine Eventually.of_forall fun M => ?_
      rw [e, ← h, mul_zero, add_zero]
      exact ⟨hg i h.symm, by simp⟩
    · filter_upwards [eventually_gt_atTop (-g (x i) / H (x i))] with M hM
      rw [div_lt_iff₀ h] at hM
      rw [e]
      exact ⟨by linarith, fun h' => by linarith, fun h' => absurd h'.1 h.ne'⟩
  obtain ⟨M, hM⟩ := (eventually_all.2 ev).exists
  exact ⟨_, hM⟩

/-- the span of the vectors of a set of names -/
abbrev Sp (x : ι → E) (Z : Set ι) : Submodule ℝ E := Submodule.span ℝ (x '' Z)

theorem Sp_empty (x : ι → E) : Sp x ∅ = ⊥ := by simp [Sp]

theorem Sp_univ (x : ι → E) : Sp x Set.univ = Submodule.span ℝ (Set.range x) := by simp [Sp]

/-- the vectors of `Z`, in their span -/
def res (x : ι → E) (Z : Set ι) : Z → Sp x Z := fun i => ⟨x i, Submodule.subset_span ⟨i, i.2, rfl⟩⟩

theorem res_image (x : ι → E) (Z : Set ι) (R : Set Z) : (Submodule.span ℝ (res x Z '' R)).map (Sp x Z).subtype = Sp x (Subtype.val '' R) := by
  rw [Submodule.map_span, Set.image_image]
  show _ = Submodule.span ℝ (x '' (Subtype.val '' R))
  rw [Set.image_image]; rfl

theorem res_span (x : ι → E) (Z : Set ι) : Submodule.span ℝ (Set.range (res x Z)) = ⊤ := by
  apply Submodule.map_injective_of_injective (Sp x Z).subtype_injective
  rw [← Set.image_univ, res_image, Set.image_univ, Subtype.range_coe, Submodule.map_top, Submodule.range_subtype]

theorem res_rank (x : ι → E) (Z : Set ι) (R : Set Z) : finrank ℝ (Submodule.span ℝ (res x Z '' R)) = finrank ℝ (Sp x (Subtype.val '' R)) := by
  rw [← res_image, Submodule.finrank_map_subtype_eq]

theorem zero_Sp {x : ι → E} {Z : Set ι} {f : Dual ℝ E} (h : ∀ i ∈ Z, f (x i) = 0) : ∀ y ∈ Sp x Z, f y = 0 := fun y hy => by
  have : Sp x Z ≤ LinearMap.ker f := by rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩; exact h i hi
  exact this hy

/-- (2) the rank of a face does not become smaller -/
theorem rank_le [Fintype ι] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {x : ι → E} {x' : ι → E'} (pos : ∃ l : Dual ℝ E, ∀ i, 0 < l (x i)) (F : FaceMap x x') :
    ∀ (r : ℕ) (H : Dual ℝ E), (∀ i, 0 ≤ H (x i)) → finrank ℝ (Sp x {i | H (x i) = 0}) = r → r ≤ finrank ℝ (Sp x' {i | H (x i) = 0}) := by
  classical
  obtain ⟨l, hl⟩ := pos
  intro r
  induction r with
  | zero => intro _ _ _; exact Nat.zero_le _
  | succ r ih =>
    intro H hH hr
    set Z : Set ι := {i | H (x i) = 0} with hZ
    have ne : ∃ i, i ∈ Z := by
      by_contra h
      push Not at h
      rw [Set.eq_empty_of_forall_notMem h, Sp_empty, finrank_bot] at hr
      omega
    obtain ⟨i0, hi0⟩ := ne
    obtain ⟨f, f1, f2⟩ : ∃ f : Dual ℝ (Sp x Z), (∀ i, 0 ≤ f (res x Z i)) ∧ finrank ℝ (Submodule.span ℝ (res x Z '' {i | f (res x Z i) = 0})) + 1 = finrank ℝ (Sp x Z) := by
      by_contra h
      push Not at h
      have := PT4Fin.gen (res x Z) (res_span x Z) (-res x Z ⟨i0, hi0⟩) (fun f h1 h2 => absurd h2 (h f h1)) (l ∘ₗ (Sp x Z).subtype) (fun i => (hl i).le)
      rw [map_neg] at this
      have p : 0 < (l ∘ₗ (Sp x Z).subtype) (res x Z ⟨i0, hi0⟩) := hl i0
      linarith
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    have gv : ∀ i : Z, g (x i) = f (res x Z i) := fun i => by rw [← hg]; rfl
    obtain ⟨G, hG⟩ := face_face x H g hH fun i hi => by rw [gv ⟨i, hi⟩]; exact f1 _
    have eZ : {i | G (x i) = 0} = Subtype.val '' {i : Z | f (res x Z i) = 0} := by
      ext i
      simp only [Set.mem_ofPred_eq, (hG i).2, Set.mem_image]
      constructor
      · rintro ⟨a, b⟩; exact ⟨⟨i, a⟩, by rw [← gv]; exact b, rfl⟩
      · rintro ⟨j, a, rfl⟩; exact ⟨j.2, by rw [gv]; exact a⟩
    have r1 : finrank ℝ (Sp x {i | G (x i) = 0}) = r := by rw [eZ, ← res_rank]; omega
    have r2 := ih G (fun i => (hG i).1) r1
    obtain ⟨G', hG'⟩ := F G fun i => (hG i).1
    have sub : {i | G (x i) = 0} ⊆ Z := fun i hi => ((hG i).2.1 hi).1
    obtain ⟨j, j1, j2⟩ : ∃ j ∈ Z, G (x j) ≠ 0 := by
      by_contra h
      push Not at h
      rw [Set.Subset.antisymm sub h, hr] at r1; omega
    have lt : Sp x' {i | G (x i) = 0} < Sp x' Z := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono sub)) fun h => j2 ((hG' j).2.1 ?_)
      refine zero_Sp (Z := {i | G (x i) = 0}) (fun i hi => (hG' i).2.2 hi) (x' j) ?_
      rw [h]; exact Submodule.subset_span ⟨j, j1, rfl⟩
    have := Submodule.finrank_lt_finrank_of_lt lt
    omega

/-- the facets of a family: the faces of codimension one -/
abbrev Fc (x : ι → E) : Type := {Z : Set ι // ∃ f : Dual ℝ E, (∀ i, 0 ≤ f (x i)) ∧ Z = {i | f (x i) = 0} ∧ finrank ℝ (Sp x Z) + 1 = finrank ℝ E}

/-- forms of the facets cut out the cone -/
theorem cut_facets [Fintype ι] [FiniteDimensional ℝ E] {x : ι → E} (hs : Submodule.span ℝ (Set.range x) = ⊤) {φ : Fc x → Dual ℝ E} (h1 : ∀ F i, 0 ≤ φ F (x i))
    (h2 : ∀ F : Fc x, F.1 = {i | φ F (x i) = 0}) {h : Dual ℝ E} (hh : ∀ i, 0 ≤ h (x i)) (y : E) (hy : ∀ F, 0 ≤ φ F y) : 0 ≤ h y := by
  refine PT4Fin.gen x hs y (fun f f1 f2 => ?_) h hh
  let F : Fc x := ⟨{i | f (x i) = 0}, f, f1, rfl, f2⟩
  have m : ∀ i, f (x i) = 0 ↔ φ F (x i) = 0 := fun i => by
    have : i ∈ F.1 ↔ i ∈ {i | φ F (x i) = 0} := by rw [← h2 F]
    exact this
  obtain ⟨j, hj⟩ : ∃ j, f (x j) ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [show {i | f (x i) = 0} = Set.univ from Set.eq_univ_of_forall hc, Set.image_univ, hs, finrank_top] at f2
    omega
  obtain ⟨c, c0, e⟩ := multiple f2 (zero_Sp fun i hi => (m i).1 hi) (zero_Sp fun i hi => hi) (z := x j) (lt_of_le_of_ne (h1 F j) fun h => hj ((m j).2 h.symm)) (f1 j)
  rw [e, LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonneg c0 (hy F)

/-- from a point of the cone in a direction that leaves the cone, to a point where a form is 0 -/
theorem exit {Φ : Type} [Finite Φ] (φ : Φ → Dual ℝ E) (y u : E) (hy : ∀ f, 0 ≤ φ f y) (K : Φ) (hK : φ K u < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ f, 0 ≤ φ f (y + t • u)) ∧ ∃ f, φ f (y + t • u) = 0 := by
  have : Nonempty {f // φ f u < 0} := ⟨⟨K, hK⟩⟩
  obtain ⟨⟨f0, h0⟩, hm⟩ := Finite.exists_min fun f : {f // φ f u < 0} => φ f.1 y / (-φ f.1 u)
  have e : ∀ (f : Φ) (t : ℝ), φ f (y + t • u) = φ f y + t * φ f u := fun f t => by rw [map_add, map_smul, smul_eq_mul]
  have p0 : 0 < -φ f0 u := by linarith
  have t0 : 0 ≤ φ f0 y / (-φ f0 u) := div_nonneg (hy f0) p0.le
  refine ⟨φ f0 y / (-φ f0 u), t0, fun f => ?_, f0, ?_⟩
  · rw [e]
    by_cases hf : φ f u < 0
    · have h1 := hm ⟨f, hf⟩
      simp only at h1
      rw [le_div_iff₀ (by linarith : 0 < -φ f u)] at h1
      linarith
    · exact add_nonneg (hy f) (mul_nonneg t0 (not_lt.1 hf))
  · rw [e, div_neg, neg_mul, div_mul_cancel₀ _ h0.ne, add_neg_cancel]

theorem span_image [Fintype ι] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {x : ι → E} {x' : ι → E'} (hs : Submodule.span ℝ (Set.range x) = ⊤) (pos : ∃ l : Dual ℝ E, ∀ i, 0 < l (x i))
    (hd : finrank ℝ E' = finrank ℝ E) (F : FaceMap x x') : Submodule.span ℝ (Set.range x') = ⊤ := by
  have h := rank_le pos F _ 0 (fun i => le_rfl) rfl
  have z : {i : ι | (0 : Dual ℝ E) (x i) = 0} = Set.univ := Set.eq_univ_of_forall fun i => rfl
  rw [z, Sp_univ, Sp_univ, hs, finrank_top] at h
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))

/-- (3) each face of the second family is a face of the first one -/
theorem faces_back : ∀ (D : ℕ) {ι E E' : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {x : ι → E} {x' : ι → E'}, finrank ℝ E = D → finrank ℝ E' = D → Submodule.span ℝ (Set.range x) = ⊤ → (∃ l : Dual ℝ E, ∀ i, 0 < l (x i)) → FaceMap x x' → FaceMap x' x := by
  classical
  intro D
  induction D with
  | zero =>
    intro ι E E' _ _ _ _ _ _ _ x x' hE _ _ pos _ g _
    obtain ⟨l, hl⟩ := pos
    have : Subsingleton E := finrank_zero_iff.1 hE
    exact ⟨0, fun i => absurd (hl i) (by rw [Subsingleton.elim (x i) 0, map_zero]; exact lt_irrefl _)⟩
  | succ n ih =>
    intro ι E E' _ _ _ _ _ _ _ x x' hE hE' hs pos F g hg
    have hs' := span_image hs pos (by rw [hE, hE']) F
    obtain ⟨l, hl⟩ := pos
    choose φ φ1 φ2 φ3 using fun K : Fc x => K.2
    choose ψ hψ using fun K : Fc x => F (φ K) (φ1 K)
    have cut := fun {h : Dual ℝ E} (hh : ∀ i, 0 ≤ h (x i)) => cut_facets hs φ1 φ2 hh
    -- a facet form is not 0
    have nz : ∀ K : Fc x, ∃ j, φ K (x j) ≠ 0 := fun K => by
      by_contra hc
      push Not at hc
      have := φ3 K
      rw [φ2 K, show {i | φ K (x i) = 0} = Set.univ from Set.eq_univ_of_forall hc, Sp_univ, hs, finrank_top] at this
      omega
    have ψp : ∀ K i, φ K (x i) ≠ 0 → 0 < ψ K (x' i) := fun K i h => lt_of_le_of_ne (hψ K i).1 fun e => h ((hψ K i).2.1 e.symm)
    -- the points where a facet form is 0
    have bd : ∀ (w : E'), (∀ K, 0 ≤ ψ K w) → (∃ K, ψ K w = 0) → 0 ≤ g w := by
      rintro w hw ⟨K0, h0⟩
      set Z : Set ι := {i | φ K0 (x i) = 0} with hZ
      have rZ : finrank ℝ (Sp x Z) = n := by have := φ3 K0; rw [φ2 K0, hE] at this; exact Nat.succ_injective this
      have rZ' : n ≤ finrank ℝ (Sp x' Z) := rank_le ⟨l, hl⟩ F n (φ K0) (φ1 K0) rZ
      have le : Sp x' Z ≤ LinearMap.ker (ψ K0) := fun y hy => zero_Sp (fun i hi => (hψ K0 i).2.2 hi) y hy
      have rk : finrank ℝ (LinearMap.ker (ψ K0)) < n + 1 := by
        rw [← hE']
        refine Submodule.finrank_lt fun h => ?_
        obtain ⟨j, hj⟩ := nz K0
        have := ψp K0 j hj
        have m : x' j ∈ LinearMap.ker (ψ K0) := by rw [h]; trivial
        rw [LinearMap.mem_ker.1 m] at this; exact lt_irrefl _ this
      have eq : Sp x' Z = LinearMap.ker (ψ K0) := Submodule.eq_of_le_of_finrank_le le (by omega)
      have rW : finrank ℝ (Sp x' Z) = n := by have := Submodule.finrank_mono le; omega
      have hwm : w ∈ Sp x' Z := by rw [eq]; exact h0
      -- the face condition for the vectors of the facet
      have FZ : FaceMap (res x Z) (res x' Z) := fun h hh => by
        obtain ⟨h1, e1⟩ := LinearMap.exists_extend h
        have v1 : ∀ i : Z, h1 (x i) = h (res x Z i) := fun i => by rw [← e1]; rfl
        obtain ⟨G, hG⟩ := face_face x (φ K0) h1 (φ1 K0) fun i hi => by rw [v1 ⟨i, hi⟩]; exact hh _
        obtain ⟨G', hG'⟩ := F G fun i => (hG i).1
        refine ⟨G' ∘ₗ (Sp x' Z).subtype, fun i => ⟨(hG' i).1, ?_⟩⟩
        rw [← v1 i]
        exact ((hG' i).2.trans (hG i).2).trans ⟨fun h => h.2, fun h => ⟨i.2, h⟩⟩
      have back := ih rZ rW (res_span x Z) ⟨l ∘ₗ (Sp x Z).subtype, fun i => hl i⟩ FZ
      have key := PT4Fin.gen (res x' Z) (res_span x' Z) ⟨w, hwm⟩ (fun f f1 f2 => ?_) (g ∘ₗ (Sp x' Z).subtype) fun i => hg i
      · exact key
      · -- a facet of the facet in the second family
        obtain ⟨h, hh⟩ := back f f1
        obtain ⟨h1, e1⟩ := LinearMap.exists_extend h
        have v1 : ∀ i : Z, h1 (x i) = h (res x Z i) := fun i => by rw [← e1]; rfl
        obtain ⟨G, hG⟩ := face_face x (φ K0) h1 (φ1 K0) fun i hi => by rw [v1 ⟨i, hi⟩]; exact (hh _).1
        obtain ⟨k, hk⟩ : ∃ k, f (res x' Z k) ≠ 0 := by
          by_contra hc
          push Not at hc
          rw [show {i | f (res x' Z i) = 0} = Set.univ from Set.eq_univ_of_forall hc, Set.image_univ, res_span, finrank_top] at f2
          omega
        have Gk : G (x k) ≠ 0 := fun h => hk ((hh k).2.1 (by rw [← v1]; exact ((hG k).2.1 h).2))
        obtain ⟨K, hK1, hK2⟩ : ∃ K, (∀ i, G (x i) = 0 → φ K (x i) = 0) ∧ φ K (x k) ≠ 0 := by
          by_contra hc
          push Not at hc
          exact Gk (zero_of_cut φ φ1 (cut fun i => (hG i).1) (fun i => (hG i).1) k hc)
        obtain ⟨c, c0, e⟩ := multiple f2 (ψ := ψ K ∘ₗ (Sp x' Z).subtype) (f := f)
          (zero_Sp fun i hi => (hψ K i).2.2 (hK1 i ((hG i).2.2 ⟨i.2, by rw [v1]; exact (hh i).2.2 hi⟩))) (zero_Sp fun i hi => hi) (z := res x' Z k) (ψp K k hK2) (f1 k)
        rw [e, LinearMap.smul_apply, smul_eq_mul]
        exact mul_nonneg c0 (hw K)
    -- all points
    have cut' : ∀ y, (∀ K, 0 ≤ ψ K y) → 0 ≤ g y := by
      intro y hy
      by_cases hne : ∃ (K : Fc x) (i : ι), φ K (x i) = 0
      · obtain ⟨K1, i, hi⟩ := hne
        obtain ⟨K2, h2⟩ : ∃ K, φ K (x i) ≠ 0 := by
          by_contra hc
          push Not at hc
          exact (hl i).ne' (zero_of_cut φ φ1 (cut fun i => (hl i).le) (fun i => (hl i).le) i fun K _ => hc K)
        obtain ⟨k, hk⟩ := nz K1
        have a1 := ψp K1 k hk
        have a2 := ψp K2 i h2
        have a3 : ψ K1 (x' i) = 0 := (hψ K1 i).2.2 hi
        let u : E' := x' k - ((ψ K2 (x' k) + 1) / ψ K2 (x' i)) • x' i
        have u1 : 0 < ψ K1 u := by simp only [u]; rw [map_sub, map_smul, a3, smul_zero, sub_zero]; exact a1
        have u2 : ψ K2 u < 0 := by
          simp only [u]; rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ a2.ne']; linarith
        obtain ⟨t, t0, b1, b2⟩ := exit ψ y u hy K2 u2
        obtain ⟨s, s0, c1, c2⟩ := exit ψ y (-u) hy K1 (by rw [map_neg]; linarith)
        have g1 := bd _ b1 b2
        have g2 := bd _ c1 c2
        rw [map_add, map_smul, smul_eq_mul] at g1 g2
        rw [map_neg] at g2
        rcases t0.eq_or_lt with h | h
        · rw [← h] at g1; linarith
        · have : 0 ≤ (s + t) * g y := by nlinarith [mul_nonneg s0 g1, mul_nonneg t0 g2]
          exact nonneg_of_mul_nonneg_right this (by linarith)
      · push Not at hne
        obtain ⟨j⟩ : Nonempty ι := by
          by_contra h
          rw [not_nonempty_iff] at h
          rw [Set.range_eq_empty, Submodule.span_empty] at hs
          have := finrank_bot ℝ E
          rw [hs, finrank_top] at this; omega
        obtain ⟨K⟩ : Nonempty (Fc x) := by
          by_contra h
          rw [not_nonempty_iff] at h
          have := cut (h := l) (fun i => (hl i).le) (-x j) fun K => h.elim K
          rw [map_neg] at this
          linarith [hl j]
        have e0 : K.1 = ∅ := by rw [φ2 K]; exact Set.eq_empty_of_forall_notMem fun i hi => hne K i hi
        have n0 := φ3 K
        rw [e0, Sp_empty, finrank_bot, hE, ← hE'] at n0
        obtain ⟨c, c0, e⟩ := multiple (W := (⊥ : Submodule ℝ E')) (by rw [finrank_bot]; exact n0) (ψ := ψ K) (f := g) (fun y hy => by rw [(Submodule.mem_bot ℝ).1 hy, map_zero])
          (fun y hy => by rw [(Submodule.mem_bot ℝ).1 hy, map_zero]) (ψp K j (hne K j)) (hg j)
        rw [e, LinearMap.smul_apply, smul_eq_mul]
        exact mul_nonneg c0 (hy K)
    -- the face as an intersection of facets
    let T : Finset (Fc x) := Finset.univ.filter fun K => ∀ i, g (x' i) = 0 → ψ K (x' i) = 0
    have ev : ∀ i, (∑ K ∈ T, φ K) (x i) = ∑ K ∈ T, φ K (x i) := fun i => LinearMap.sum_apply _ _ _
    refine ⟨∑ K ∈ T, φ K, fun i => ⟨by rw [ev]; exact Finset.sum_nonneg fun K _ => φ1 K i, ?_⟩⟩
    rw [ev, Finset.sum_eq_zero_iff_of_nonneg fun K _ => φ1 K i]
    constructor
    · intro h
      exact zero_of_cut ψ (fun K i => (hψ K i).1) cut' hg i fun K hK => (hψ K i).2.2 (h K (Finset.mem_filter.2 ⟨Finset.mem_univ _, hK⟩))
    · intro h K hK
      exact (hψ K i).2.1 ((Finset.mem_filter.1 hK).2 i h)

/-- **If each face of a polytope is a face of a second family of the same dimension, then the two have the same faces.** -/
theorem same_faces [Fintype ι] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {x : ι → E} {x' : ι → E'} (hd : finrank ℝ E' = finrank ℝ E) (hs : Submodule.span ℝ (Set.range x) = ⊤)
    (pos : ∃ l : Dual ℝ E, ∀ i, 0 < l (x i)) (F : FaceMap x x') (Z : Set ι) :
    (∃ H : Dual ℝ E, (∀ i, 0 ≤ H (x i)) ∧ Z = {i | H (x i) = 0}) ↔ ∃ H' : Dual ℝ E', (∀ i, 0 ≤ H' (x' i)) ∧ Z = {i | H' (x' i) = 0} := by
  constructor
  · rintro ⟨H, h1, rfl⟩
    obtain ⟨H', h⟩ := F H h1
    exact ⟨H', fun i => (h i).1, Set.ext fun i => (h i).2.symm⟩
  · rintro ⟨H, h1, rfl⟩
    obtain ⟨H', h⟩ := faces_back _ rfl hd hs pos F H h1
    exact ⟨H', fun i => (h i).1, Set.ext fun i => (h i).2.symm⟩

/-- coordinates in which a given form is the first coordinate -/
theorem coordinates [FiniteDimensional ℝ E] {d : ℕ} (hd : finrank ℝ E = d + 1) (l : Dual ℝ E) (hl : l ≠ 0) : ∃ Θ : E ≃ₗ[ℝ] (ℝ × (Fin d → ℝ)), ∀ z, (Θ z).1 = l z := by
  obtain ⟨z0, hz0⟩ : ∃ z, l z ≠ 0 := by
    by_contra h
    push Not at h
    exact hl (LinearMap.ext h)
  have hs : Function.Surjective l := fun t => ⟨(t / l z0) • z0, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hz0]⟩
  have hk := LinearMap.finrank_range_add_finrank_ker l
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self, hd] at hk
  let φ : LinearMap.ker l ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
  obtain ⟨p, hp⟩ := LinearMap.exists_extend φ.toLinearMap
  have hp' : ∀ (z : E) (hz : z ∈ LinearMap.ker l), p z = φ ⟨z, hz⟩ := fun z hz => LinearMap.congr_fun hp ⟨z, hz⟩
  have inj : Function.Injective (l.prod p) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h1 : l z = 0 := congrArg Prod.fst hz
    have h2 : p z = 0 := congrArg Prod.snd hz
    rw [hp' z h1, LinearEquiv.map_eq_zero_iff] at h2
    exact congrArg Subtype.val h2
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq (l.prod p) inj (by rw [hd, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]; omega), fun z => rfl⟩

/-- **The face condition and the definition of projective uniqueness agree.** Let `v` be the vertices of a `d`-polytope `P`. The vectors `(1, v i)` have the property `HPU`, "each family in which each face of `P` is a face is a linear image, up to positive factors", if and only if `P` is projectively
unique: each isomorphism of the face lattice of `P` onto that of a polytope is induced by a projective map. -/
theorem hpu_iff [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ} (hv : IsPolytope v) : HPU (fun i => ((1, v i) : ℝ × (Fin d → ℝ))) ↔ ProjectivelyUnique v := by
  constructor
  · intro h κ _ w _ σ hσ
    obtain ⟨g, k, hg⟩ := h (ℝ × (Fin d → ℝ)) rfl (fun i => (1, w (σ i))) fun H hH => by
      obtain ⟨H', h1, h2⟩ := (PT4Fin.face_iff w _).1 ((hσ _).1 ((PT4Fin.face_iff v {i | H (1, v i) = 0}).2 ⟨H, hH, rfl⟩))
      refine ⟨H', fun i => ⟨h1 _, ?_⟩⟩
      have : σ i ∈ σ '' {i | H (1, v i) = 0} ↔ H' (1, w (σ i)) = 0 := by rw [h2]; rfl
      rw [← this, σ.injective.mem_set_image]; rfl
    refine ⟨g, fun i => (k i)⁻¹, fun i => ⟨inv_pos.2 (hg i).1, ?_⟩⟩
    rw [(hg i).2, smul_smul, inv_mul_cancel₀ (hg i).1.ne', one_smul]
  · intro h E' _ _ _ hd x' F
    have F' : FaceMap (fun i => ((1, v i) : ℝ × (Fin d → ℝ))) x' := F
    have hs := PT4Fin.span_of_affine v hv.1
    have pos : ∃ l : Dual ℝ (ℝ × (Fin d → ℝ)), ∀ i, 0 < l (1, v i) := ⟨LinearMap.fst ℝ ℝ _, fun i => one_pos⟩
    have hd' : finrank ℝ E' = d + 1 := by rw [hd]; exact PT4Fin.finrank_Eh d
    obtain ⟨l, hl⟩ := F (LinearMap.fst ℝ ℝ _) fun i => zero_le_one
    have lp : ∀ i, 0 < l (x' i) := fun i => lt_of_le_of_ne (hl i).1 fun e => one_ne_zero ((hl i).2.1 e.symm)
    have hs' := span_image hs pos hd F'
    have l0 : l ≠ 0 := by
      rintro rfl
      have : IsEmpty ι := ⟨fun i => lt_irrefl _ (lp i)⟩
      rw [Set.range_eq_empty, Submodule.span_empty] at hs'
      have := finrank_bot ℝ E'
      rw [hs', finrank_top] at this; omega
    obtain ⟨Θ, hΘ⟩ := coordinates hd' l l0
    let w : ι → Fin d → ℝ := fun i => (l (x' i))⁻¹ • (Θ (x' i)).2
    have hw : ∀ i, Θ (x' i) = l (x' i) • ((1, w i) : ℝ × (Fin d → ℝ)) := fun i =>
      Prod.ext (by rw [hΘ]; exact (mul_one _).symm) (by simp only [w, Prod.smul_snd]; rw [smul_smul, mul_inv_cancel₀ (lp i).ne', one_smul])
    -- the faces of `w` are the faces of `x'`
    have fw : ∀ Z : Set ι, IsFace w Z ↔ ∃ H' : Dual ℝ E', (∀ i, 0 ≤ H' (x' i)) ∧ Z = {i | H' (x' i) = 0} := fun Z => by
      rw [PT4Fin.face_iff]
      constructor
      · rintro ⟨f, h1, h2⟩
        have e : ∀ i, (f ∘ₗ Θ.toLinearMap) (x' i) = l (x' i) * f (1, w i) := fun i => by
          show f (Θ (x' i)) = _
          rw [hw, map_smul, smul_eq_mul]
        refine ⟨f ∘ₗ Θ.toLinearMap, fun i => by rw [e]; exact mul_nonneg (lp i).le (h1 i), ?_⟩
        rw [h2]; ext i
        show f (1, w i) = 0 ↔ (f ∘ₗ Θ.toLinearMap) (x' i) = 0
        rw [e, mul_eq_zero, or_iff_right (lp i).ne']
      · rintro ⟨H, h1, h2⟩
        have e : ∀ i, (H ∘ₗ Θ.symm.toLinearMap) (1, w i) = (l (x' i))⁻¹ * H (x' i) := fun i => by
          have : ((1, w i) : ℝ × (Fin d → ℝ)) = (l (x' i))⁻¹ • Θ (x' i) := by rw [hw, smul_smul, inv_mul_cancel₀ (lp i).ne', one_smul]
          show H (Θ.symm (1, w i)) = _
          rw [this, map_smul, LinearEquiv.symm_apply_apply, map_smul, smul_eq_mul]
        refine ⟨H ∘ₗ Θ.symm.toLinearMap, fun i => by rw [e]; exact mul_nonneg (inv_pos.2 (lp i)).le (h1 i), ?_⟩
        rw [h2]; ext i
        show H (x' i) = 0 ↔ (H ∘ₗ Θ.symm.toLinearMap) (1, w i) = 0
        rw [e, mul_eq_zero, or_iff_right (inv_pos.2 (lp i)).ne']
    have iso : ∀ Z : Set ι, IsFace v Z ↔ IsFace w Z := fun Z => by rw [fw, PT4Fin.face_iff]; exact same_faces hd hs pos F' Z
    have sw : Submodule.span ℝ (Set.range fun i => ((1, w i) : ℝ × (Fin d → ℝ))) = ⊤ := by
      rw [eq_top_iff]
      have : (⊤ : Submodule ℝ (ℝ × (Fin d → ℝ))) = (Submodule.span ℝ (Set.range x')).map Θ.toLinearMap := by rw [hs', Submodule.map_top, LinearEquiv.range]
      rw [this, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      show Θ (x' i) ∈ _
      rw [hw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have pw : IsPolytope w := ⟨PT4Fin.affine_of_span w sw, PT4Fin.convexIndependent_of_faces w fun j => (iso _).1 (PT4Fin.face_vertex v hv.2 j)⟩
    obtain ⟨g, k, hg⟩ := h ι w pw (Equiv.refl ι) fun Z => by rw [Equiv.coe_refl, Set.image_id]; exact iso Z
    refine ⟨g.trans Θ.symm, fun i => l (x' i) * (k i)⁻¹, fun i => ⟨mul_pos (lp i) (inv_pos.2 (hg i).1), ?_⟩⟩
    apply Θ.injective
    rw [map_smul, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, (hg i).2, hw, smul_smul, mul_assoc, inv_mul_cancel₀ (hg i).1.ne', mul_one]; rfl

end UniquePolytopes.FaceCondition
