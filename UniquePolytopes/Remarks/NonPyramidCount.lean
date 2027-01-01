/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.NonPyramids
public import UniquePolytopes.ShortProofs.Count

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false

/-!
# The number of types of projectively unique polytopes that are not pyramids

HAND PROOF. The names are those of the module NonPyramids. (1) `link`. The faces of the split family that contain the vertex `(x_v, 1)` are in bijection with the faces of `x`, if the second new vertex takes the place
of `v`: from `H` one gets `H - H(x_v) t`, and back one restricts to `t = 0`. So the split type together with the name of this vertex determines the type of `x` (`unsplit`). A split type with `M + 1`
vertices comes from at most `M + 1` types (`Fam.step`). After `r` splittings at least `K / N^r` types are left from `K` types, if no polytope has more than `N` vertices (`Fam.steps`).
(2) The proof of the first count of Section 7 in dimension 4 gives `K >= N^((1-3h)N)` types `P_{n,T}` with `N - r` vertices, where `r = d - 4` (`base`, with the multiplicity `N^8`, the choice of `n` and the estimates of the module
ShortProofs.Count). (3) `N^((1-3h)N) / N^r >= N^((1-e)N) + 1` for all large `N`, if `6h <= e`.

PRINTED TEXT.
Proposition 7.1:
Let $d\ge4$.
(a) For each $N\ge384+(d-4)$ there is a projectively unique $d$-polytope with exactly $N$ vertices that is not a pyramid. Hence there are infinitely many combinatorial types of such polytopes.
(b) Let $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(1-\varepsilon)N}$ projectively unique $d$-polytopes with exactly $N$ vertices that are not pyramids, no two of them combinatorially equivalent.

STATEMENTS.
* `non_pyramid_count` : the statement `Theorem_1_2` of `UniquePolytopes.Challenge` with `1 - ε` in place of `4 - ε` and with the additional property `not IsPyramid`.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* `non_pyramid_count` : SAME, for part (b).
-/

namespace UniquePolytopes.Strength.Split

open Module PU6

/-! ### 1. Faces of the split polytope at one of the two new vertices -/

section faces

variable {ι κ E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- the faces, by linear forms -/
def HFace (x : ι → E) (Z : Set ι) : Prop := ∃ H : Dual ℝ E, (∀ i, 0 ≤ H (x i)) ∧ Z = {i | H (x i) = 0}

/-- the face lattices are isomorphic -/
def HEq (x : ι → E) (y : κ → F) : Prop := ∃ σ : ι ≃ κ, ∀ Z, HFace x Z ↔ HFace y (σ '' Z)

theorem HEq.refl (x : ι → E) : HEq x x := ⟨Equiv.refl _, fun Z => by simp⟩
theorem HEq.symm {x : ι → E} {y : κ → F} (h : HEq x y) : HEq y x := by
  obtain ⟨σ, h⟩ := h
  exact ⟨σ.symm, fun Z => by rw [h, σ.image_symm_image]⟩
theorem HEq.trans {μ G : Type} [AddCommGroup G] [Module ℝ G] {x : ι → E} {y : κ → F} {z : μ → G} (h : HEq x y) (h' : HEq y z) : HEq x z := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨τ, h'⟩ := h'
  exact ⟨σ.trans τ, fun Z => by rw [h, h', Equiv.coe_trans, Set.image_comp]⟩

/-- linear forms on the vectors and affine functions on the points give the same faces -/
theorem face_iff {d : ℕ} (Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E) {x : ι → E} {v : ι → Fin d → ℝ} {t : ι → ℝ} (h : ∀ i, 0 < t i ∧ x i = t i • Θ (1, v i)) (Z : Set ι) :
    HFace x Z ↔ IsFace v Z := by
  constructor
  · rintro ⟨H, h1, rfl⟩
    have e : ∀ i, H (x i) = t i * (H (Θ (1, 0)) + ∑ k, H (Θ (0, Pi.single k 1)) * v i k) := fun i => by
      rw [(h i).2, map_smul, smul_eq_mul]
      have := dual_coord (H.comp Θ.toLinearMap) 1 (v i)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, one_mul] at this
      rw [this]
    refine ⟨H (Θ (1, 0)), fun k => H (Θ (0, Pi.single k 1)), fun i => ?_, ?_⟩
    · have := h1 i; rw [e] at this
      exact nonneg_of_mul_nonneg_right this (h i).1
    · ext i
      simp only [Set.mem_ofPred_eq, e, mul_eq_zero, (h i).1.ne', false_or]
  · rintro ⟨b, a, h1, rfl⟩
    let H : Dual ℝ E := (b • LinearMap.fst ℝ ℝ (Fin d → ℝ) + (∑ k, a k • LinearMap.proj k) ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ)) ∘ₗ Θ.symm.toLinearMap
    have e : ∀ i, H (x i) = t i * (b + ∑ k, a k * v i k) := fun i => by
      rw [(h i).2, map_smul, smul_eq_mul]
      simp [H]
    refine ⟨H, fun i => by rw [e]; exact mul_nonneg (h i).1.le (h1 i), ?_⟩
    ext i
    simp only [Set.mem_ofPred_eq, e, mul_eq_zero, (h i).1.ne', false_or]

/-- the names after the splitting, without `some v` -/
def nm [DecidableEq ι] (v u : ι) : Option ι := if u = v then none else some u

theorem nm_inj [DecidableEq ι] (v : ι) : Function.Injective (nm v) := by
  intro a b h
  unfold nm at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · exact Option.some.inj h

theorem nm_ne [DecidableEq ι] (v u : ι) : nm v u ≠ some v := by
  unfold nm; split_ifs with h
  · simp
  · simpa using h

theorem nm_sur [DecidableEq ι] (v : ι) {j : Option ι} (h : j ≠ some v) : ∃ u, nm v u = j := by
  rcases j with _ | j
  · exact ⟨v, by simp [nm]⟩
  · exact ⟨j, by have : j ≠ v := fun e => h (by rw [e]); simp [nm, this]⟩

/-- the faces that contain one of the two new vertices are the faces of the old polytope -/
theorem link [DecidableEq ι] (x : ι → E) (v : ι) (Z : Set ι) : HFace x Z ↔ HFace (spl x v) (insert (some v) (nm v '' Z)) := by
  constructor
  · rintro ⟨H, h1, rfl⟩
    refine ⟨H ∘ₗ LinearMap.fst ℝ E ℝ - H (x v) • LinearMap.snd ℝ E ℝ, ?_, ?_⟩
    · rintro (_ | i)
      · have := h1 v; simp [spl]; linarith
      · by_cases hi : i = v
        · simp [spl, hi]
        · simpa [spl, hi] using h1 i
    · ext j
      by_cases hj : j = some v
      · subst hj; simp [spl]
      · obtain ⟨u, rfl⟩ := nm_sur v hj
        rw [Set.mem_insert_iff, (nm_inj v).mem_set_image]
        simp only [hj, false_or, Set.mem_ofPred_eq]
        by_cases hu : u = v
        · subst hu
          simp only [nm, ite_true, spl, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul]
          constructor <;> intro q <;> linarith
        · simp [nm, spl, hu]
  · rintro ⟨H, h1, h2⟩
    have a0 : H (x v, 1) = 0 := by
      have : some v ∈ {i | H (spl x v i) = 0} := by rw [← h2]; exact Set.mem_insert _ _
      rw [← spl_some x v]; exact this
    have e1 : ∀ u, u ≠ v → H (x u, 0) = H (spl x v (nm v u)) := fun u hu => by simp [nm, spl, hu]
    have e2 : H (x v, 0) = 1 / 2 * H (spl x v (nm v v)) := by
      have e : ((x v, 0) : E × ℝ) = (1 / 2 : ℝ) • ((x v, 1) + (x v, -1)) := by
        ext
        · simp only [Prod.smul_fst, Prod.fst_add]; module
        · simp
      rw [e, map_smul, map_add, a0, zero_add]; simp [nm, spl]
    refine ⟨H ∘ₗ LinearMap.inl ℝ E ℝ, fun u => ?_, ?_⟩
    · show 0 ≤ H (x u, 0)
      by_cases hu : u = v
      · rw [hu, e2]; exact mul_nonneg (by norm_num) (h1 _)
      · rw [e1 u hu]; exact h1 _
    · ext u
      have m : u ∈ Z ↔ H (spl x v (nm v u)) = 0 := by
        have : nm v u ∈ insert (some v) (nm v '' Z) ↔ nm v u ∈ {i | H (spl x v i) = 0} := by rw [h2]
        rwa [Set.mem_insert_iff, (nm_inj v).mem_set_image, or_iff_right (nm_ne v u)] at this
      rw [m]
      show _ ↔ H (x u, 0) = 0
      by_cases hu : u = v
      · rw [hu, e2]; simp
      · rw [e1 u hu]

/-- an isomorphism of split polytopes that maps a new vertex to a new vertex gives an isomorphism of the old polytopes -/
theorem unsplit [DecidableEq ι] [DecidableEq κ] (x : ι → E) (v : ι) (y : κ → F) (w : κ) (ρ : Option ι ≃ Option κ)
    (h : ∀ Z, HFace (spl x v) Z ↔ HFace (spl y w) (ρ '' Z)) (hv : ρ (some v) = some w) : HEq x y := by
  have ex : ∀ u, ∃ u', nm w u' = ρ (nm v u) := fun u => nm_sur w fun e => nm_ne v u (ρ.injective (by rw [e, hv]))
  choose τ hτ using ex
  have inj : Function.Injective τ := fun a b e => nm_inj v (ρ.injective (by rw [← hτ, ← hτ, e]))
  have sur : Function.Surjective τ := fun u' => by
    obtain ⟨u, hu⟩ := nm_sur v (j := ρ.symm (nm w u')) (fun e => nm_ne w u' (by rw [← hv, ← e, Equiv.apply_symm_apply]))
    exact ⟨u, nm_inj w (by rw [hτ, hu, Equiv.apply_symm_apply])⟩
  refine ⟨Equiv.ofBijective τ ⟨inj, sur⟩, fun Z => ?_⟩
  rw [link x v, h, link y w, Set.image_insert_eq, hv]
  have : ρ '' (nm v '' Z) = nm w '' (Equiv.ofBijective τ ⟨inj, sur⟩ '' Z) := by
    rw [← Set.image_comp, ← Set.image_comp]
    exact Set.image_congr fun u _ => (hτ u).symm
  rw [this]

end faces

/-! ### 2. Families of types under splitting -/

/-- `K` types with `M` vertices, none a pyramid, each with a vertex that can be split -/
def Fam (K M : ℕ) (E : Type) [AddCommGroup E] [Module ℝ E] : Prop :=
  ∃ (ι : Fin K → Type) (_ : ∀ i, Fintype (ι i)) (x : ∀ i, ι i → E),
    (∀ i, Fintype.card (ι i) = M ∧ HPoly (x i) ∧ HPU (x i) ∧ Np (x i) ∧ ∃ v, Rig (x i) v) ∧ ∀ i j, i ≠ j → ¬ HEq (x i) (x j)

theorem Fam.step {K M : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (h : Fam K M E) (K' : ℕ) (hK : K' * (M + 1) ≤ K) :
    Fam K' (M + 1) (E × ℝ) := by
  classical
  obtain ⟨ι, i1, x, h1, h2⟩ := h
  choose hc hp hu hn v hr using h1
  obtain ⟨φ, hφ⟩ := PT4.Cap.Cnt.classes (fun a b : Fin K => HEq (spl (x a) (v a)) (spl (x b) (v b))) (fun _ => HEq.refl _) (fun _ _ h => h.symm)
    (fun _ _ _ h h' => h.trans h') (M + 1) (Nat.succ_pos _) (fun a => by
      choose σ hσ using fun b : {b : Fin K // HEq (spl (x a) (v a)) (spl (x b) (v b))} => b.2
      have inj : Function.Injective fun b => (σ b).symm (some (v b.1)) := by
        intro b c e
        by_contra hbc
        refine h2 b.1 c.1 (fun e => hbc (Subtype.ext e)) (unsplit _ (v b.1) _ (v c.1) ((σ b).symm.trans (σ c)) (fun Z => ?_) ?_)
        · rw [Equiv.coe_trans, Set.image_comp, ← hσ c, hσ b, (σ b).image_symm_image]
        · have e' : (σ b).symm (some (v b.1)) = (σ c).symm (some (v c.1)) := e
          rw [Equiv.trans_apply, e', Equiv.apply_symm_apply]
      have := Nat.card_le_card_of_injective _ inj
      rwa [Nat.card_eq_fintype_card (α := Option (ι a)), Fintype.card_option, hc] at this) K' (by simpa using hK)
  refine ⟨fun i => Option (ι (φ i)), fun i => inferInstance, fun i => spl (x (φ i)) (v (φ i)), fun i => ⟨by rw [Fintype.card_option, hc], HPoly_spl (hp _) _,
    HPU_spl (hp _) (hu _) (hr _), Np_spl (hn _) _, _, Rig_spl (hp _) (hn _) (hr _)⟩, hφ⟩

theorem Fam.steps {K M N : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (h : Fam K M E) (r : ℕ) : ∀ K' : ℕ, K' * N ^ r ≤ K → M + r ≤ N →
    ∃ (E' : Type) (_ : AddCommGroup E') (_ : Module ℝ E') (_ : FiniteDimensional ℝ E'), finrank ℝ E' = finrank ℝ E + r ∧ Fam K' (M + r) E' := by
  induction r with
  | zero =>
    intro K' hK _
    refine ⟨E, inferInstance, inferInstance, inferInstance, rfl, ?_⟩
    obtain ⟨ι, i1, x, h1, h2⟩ := h
    have hK : K' ≤ K := by simpa using hK
    exact ⟨fun i => ι (Fin.castLE hK i), fun i => inferInstance, fun i => x (Fin.castLE hK i), fun i => h1 _, fun i j hij => h2 _ _ fun e => hij (Fin.castLE_injective hK e)⟩
  | succ r ih =>
    intro K' hK hM
    obtain ⟨E', i1, i2, i3, h1, h2⟩ := ih (K' * N) (by rw [mul_assoc, ← pow_succ']; exact hK) (by omega)
    exact ⟨E' × ℝ, inferInstance, inferInstance, inferInstance, by rw [finrank_prod, finrank_self, h1]; ring, h2.step K' (Nat.mul_le_mul_left _ (by omega))⟩

/-! ### 3. The families in dimension 4 -/

open PT4.Lnk in
open PT4.Cap (Cl) in
open private ShortProofs.Count.multiplicity from UniquePolytopes.ShortProofs.Count in
theorem base {n N k K : ℕ} (hn : 42 ≤ n) (h5 : n.Coprime 5) (hN : 8 * n + k ≤ N) (hK : K * N ^ 8 ≤ (n * ((n - 46) / 2)).choose k) :
    Fam K (8 * n + k) PT4.Cap.E5 := by
  classical
  let : NeZero n := ⟨by omega⟩
  obtain ⟨A, hA, hc⟩ := exists_T (n := n) (n * ((n - 46) / 2)) le_rfl
  let D := ↥(A.powersetCard k)
  have good : ∀ T : D, Allowed T.val := fun T c h => hA c ((Finset.mem_powersetCard.mp T.property).1 h)
  have hsize : K * N ^ 8 ≤ Fintype.card D := by
    unfold D
    rw [Fintype.card_coe, Finset.card_powersetCard, hc]
    exact hK
  have h7 : 7 ≤ n := by omega
  have fc : ∀ (T : D) (Z), HFace (vx fun s : T.val => (s : Cl n)) Z ↔ IsFace (P T.val) Z := fun T => by
    choose t ht using vx_pt h7 fun s : T.val => (s : Cl n)
    exact face_iff Th ht
  obtain ⟨f, hf⟩ := PT4.Cap.Cnt.classes (fun S T : D => CombEquiv (P S.val) (P T.val))
    (fun _ => PT4.Cap.Cnt.ce_refl _) (fun _ _ h => PT4.Cap.Cnt.ce_symm h) (fun _ _ _ h h' => PT4.Cap.Cnt.ce_trans h h')
    (N ^ 8) (pow_pos (by omega) _) (ShortProofs.Count.multiplicity hn h5 hN A hA) K hsize
  refine ⟨fun i => Vx n (f i).val, fun i => inferInstance, fun i => vx fun s : (f i).val => (s : Cl n), fun i => ?_, fun i j hij h => hf i j hij ?_⟩
  · have hg := good_of_allowed (good (f i))
    have hp := hpoly hn (unit5 h5) _ hg
    refine ⟨?_, hp, hpu hn (unit5 h5) _ hg, np hn _, .inl (.inl 0), rig_of_far hp (w := .inl (.inl ((2 : ℕ) : ZMod n))) ?_ fun H a b c => far hn _ H a b c⟩
    · have h := (theorem1 hn h5 _ (good (f i))).2.2
      rw [Nat.card_eq_fintype_card, (Finset.mem_powersetCard.mp (f i).property).2] at h
      exact h
    · intro e
      have e' : ((2 : ℕ) : ZMod n) = 0 := by simpa using e
      exact PT4.Lnk.Ker.small_ne (n := n) hn 0 2 (by norm_num) (by norm_num) (by rw [e']; simp)
  · obtain ⟨σ, hσ⟩ := h
    exact ⟨σ, fun Z => by rw [← fc, hσ, fc]⟩

end UniquePolytopes.Strength.Split

namespace UniquePolytopes.Strength

open Module UniquePolytopes.Challenge

theorem not_pyr {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E] {d : ℕ} {x : ι → E} (h : Split.Np x) {v : ι → Fin d → ℝ} (Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E) {t : ι → ℝ}
    (ht : ∀ i, 0 < t i ∧ x i = t i • Θ (1, v i)) : ¬ IsPyramid v := by
  rintro ⟨F, i, hF⟩
  have hd := F.2.2
  rw [hF] at hd
  have : Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' {j | j ≠ i}) = ⊤ := by
    have h6 : (⊤ : Submodule ℝ E) ≤ (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' {j | j ≠ i})).map Θ.toLinearMap := by
      rw [← h i]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, (ht j).2]
      exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, hj, rfl⟩))
    rw [eq_top_iff]
    intro p _
    obtain ⟨q, hq, e⟩ := h6 (Submodule.mem_top (x := Θ p))
    rwa [← Θ.injective e]
  rw [this, finrank_top, finrank_prod, finrank_self, finrank_fin_fun] at hd
  omega

open private ShortProofs.Count.budget ShortProofs.Count.parameters ShortProofs.Count.log_bound from UniquePolytopes.ShortProofs.Count in
/-- **Proposition 7.1 (b).** Let `d ≥ 4` and `ε > 0`. For all sufficiently large `N` there are at least `N ^ ((1 - ε) N)` projectively unique `d`-polytopes with
exactly `N` vertices that are not pyramids, no two of them combinatorially equivalent. -/
theorem non_pyramid_count (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ ((1 - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t) ∧ ¬ IsPyramid (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  let η := min ε (1 / 2)
  have e0 : 0 < η := lt_min hε (by norm_num)
  have e1 : η ≤ 1 / 2 := min_le_right _ _
  have e2 : η ≤ ε := min_le_left _ _
  let δ := η / 6
  have hd₀ : 0 < δ := by positivity
  have hd₁ : δ ≤ 1 / 4 := by simp only [δ]; linarith
  let B := max ((64 + 2 * (r : ℝ)) / δ) (6912 / δ ^ 3)
  obtain ⟨N₀, h₀⟩ := exists_nat_ge (Real.exp B)
  obtain ⟨N₁, h₁⟩ := exists_nat_ge (2 * (r + 1) / η)
  refine ⟨max 2 (max N₀ N₁), fun N hN => ?_⟩
  have hn : 2 ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hn₀ : 0 < (N : ℝ) := by linarith
  have hl : B ≤ Real.log N := (Real.le_log_iff_exp_le hn₀).mpr (h₀.trans (by exact_mod_cast (show N₀ ≤ N by omega)))
  have hb := ShortProofs.Count.log_bound hn₀ hd₀ ((le_max_right _ _).trans hl)
  obtain ⟨n, k, h42, h5, he, hk, h9, hm⟩ := ShortProofs.Count.parameters r N δ hd₀ hd₁ hn ((le_max_left _ _).trans hl) hb
  obtain ⟨K, hK, hc⟩ := ShortProofs.Count.budget hd₀ hd₁ hn hk h9 hm
  obtain ⟨E', i1, i2, i3, h1, ι, i4, x, h2, h3⟩ := (Split.base h42 h5 (show 8 * n + k ≤ N by omega) hc).steps (N := N) r (K / N ^ r) (Nat.div_mul_le_self _ _) (by omega)
  rw [he] at h2
  have h1' : finrank ℝ E' = 4 + r + 1 := by rw [h1, finrank_fin_fun]; omega
  let s : ∀ i, Fin N ≃ ι i := fun i => (finCongr (h2 i).1.symm).trans (Fintype.equivFin _).symm
  choose v Θ t ht hv hu using fun i => PT4.Cap.Cnt.affine_of_homog' h1' (x i ∘ s i) (PU6.HPoly_equiv (x i) (s i) (h2 i).2.1) (PU6.HPU_equiv (x i) (s i) (h2 i).2.2.1)
  refine ⟨K / N ^ r, v, ?_, fun i => ⟨hv i, hu i, ?_⟩, fun i j hij hq => h3 i j hij ?_⟩
  · -- the number
    set X := (N : ℝ) ^ ((1 - η) * N)
    have hN1 : 1 ≤ (N : ℝ) := by linarith
    have hX : 1 ≤ X := Real.one_le_rpow hN1 (mul_nonneg (by linarith) hn₀.le)
    have hr : (r : ℝ) + 1 ≤ η / 2 * N := by
      have : 2 * ((r : ℝ) + 1) / η ≤ N := h₁.trans (by exact_mod_cast (show N₁ ≤ N by omega))
      rw [div_le_iff₀ e0] at this; linarith
    have key : (X + 1) * (N : ℝ) ^ r ≤ K := by
      calc (X + 1) * (N : ℝ) ^ r ≤ (X * N) * (N : ℝ) ^ r := by gcongr; nlinarith
        _ = (N : ℝ) ^ ((1 - η) * N + (r + 1)) := by
            rw [Real.rpow_add hn₀, Real.rpow_add hn₀, Real.rpow_natCast, Real.rpow_one]; ring
        _ ≤ (N : ℝ) ^ ((1 - 3 * δ) * N) := Real.rpow_le_rpow_of_exponent_le hN1 (by simp only [δ]; linarith)
        _ ≤ K := hK
    have hlt : (K : ℝ) < ((K / N ^ r : ℕ) + 1) * (N : ℝ) ^ r := by
      have := Nat.lt_mul_div_succ K (pow_pos (show 0 < N by omega) r)
      have h' : K < (K / N ^ r + 1) * N ^ r := by rw [mul_comm]; exact this
      exact_mod_cast h'
    have := lt_of_mul_lt_mul_right (key.trans_lt hlt) (by positivity)
    calc (N : ℝ) ^ ((1 - ε) * N) ≤ X := Real.rpow_le_rpow_of_exponent_le hN1 (mul_le_mul_of_nonneg_right (by linarith) hn₀.le)
      _ ≤ _ := by linarith
  · refine not_pyr (x := x i ∘ s i) (fun a => ?_) (Θ i) (ht i)
    rw [← (h2 i).2.2.2.1 (s i a), Set.image_comp]
    congr 1
    congr 1
    ext b
    constructor
    · rintro ⟨c, hc, rfl⟩; exact fun e => hc ((s i).injective e)
    · intro hb; exact ⟨(s i).symm b, fun e => hb (by rw [← e, Equiv.apply_symm_apply]), Equiv.apply_symm_apply _ _⟩
  · have f : ∀ i Z, Split.HFace (x i) Z ↔ IsFace (v i) ((s i).symm '' Z) := fun i Z => by
      refine Iff.trans ?_ (Split.face_iff (Θ i) (ht i) _)
      have e : ∀ H : Dual ℝ E', {a | H ((x i ∘ s i) a) = 0} = (s i).symm '' {a | H (x i a) = 0} := fun H => by
        ext a; constructor
        · intro ha; exact ⟨s i a, ha, Equiv.symm_apply_apply _ _⟩
        · rintro ⟨b, hb, rfl⟩; show H (x i (s i ((s i).symm b))) = 0; rw [Equiv.apply_symm_apply]; exact hb
      constructor
      · rintro ⟨H, a, rfl⟩; exact ⟨H, fun j => a _, (e H).symm⟩
      · rintro ⟨H, a, b⟩
        refine ⟨H, fun j => by simpa using a ((s i).symm j), (s i).symm.injective.image_injective ?_⟩
        rw [b, e]
    obtain ⟨σ, hσ⟩ := hq
    refine ⟨((s i).symm.trans σ).trans (s j), fun Z => ?_⟩
    rw [f, hσ, f, ← Set.image_comp, ← Set.image_comp]
    refine iff_of_eq (congrArg _ (Set.image_congr fun a _ => ?_))
    simp

end UniquePolytopes.Strength

#print axioms UniquePolytopes.Strength.non_pyramid_count
