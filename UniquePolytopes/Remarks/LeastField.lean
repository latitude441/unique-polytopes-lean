/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Challenge
public import UniquePolytopes.Statements
public import Library.KFields.Conv
public import Library.GridLayout.Completion

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The least field of a projectively unique polytope

HAND PROOF. Let `P` be a projectively unique `d`-polytope with vertices `v_i`, and put `x_i = (1, v_i)`. Choose a basis `x_j`, `j` in `J`, among the `x_i`, and write
`x_i = sum_j C_{ji} x_j`. Join the row `j` and the column `i` if `C_{ji}` is not zero. Choose a root in each component of this bipartite graph, and let `p` be the product of
the entries (and of their inverses on the way back) along a chosen walk from the root. Let `N_{ji}` be `C_{ji}` divided by the product of the factors of `j` and `i`, and let `K` be the
field that the numbers `N_{ji}` generate over `Q`.
(1) `K` lies in each field of realization. Let `w` be a realization over `L`. The isomorphism is induced by a projective map, so the matrix `C'` of `w` is `C` with its rows and columns
multiplied by nonzero factors. The entries of `C'` lie in `L` (Cramer), and the normal form does not change under such factors. So all `N_{ji}` lie in `L`.
(2) There is a realization over `K`. The columns of `N` are the vectors `x_i` in other coordinates, up to factors that are not zero. A linear form that is positive on all `x_i`
(first coordinate) can be moved to a rational form in the new coordinates, because positivity on finitely many vectors is open. Divide each column, with its sign, by the value of
this form. This gives a realization with coordinates in `K`.
(3) `K` has finite degree over `Q`. The polytope has a realization with algebraic coordinates (a semialgebraic set that is defined over `Q` and is not empty has an algebraic point), and by (1)
`K` lies in the field that these finitely many algebraic numbers generate.
For `least_fields_of_dim_four`: (3) gives one direction, and Theorem 1.4 of the paper gives the other one.

PRINTED TEXT.
Proposition 11.3:
Each projectively unique polytope has a least field of realization, and it is a real number field. In dimension $4$ the least fields of realization of the projectively unique polytopes are exactly the real number fields, and each of them belongs to infinitely many combinatorial types.

STATEMENTS.
* `least_field` : for each finite family `v` of points in `Fin d -> R` that are the vertices of a polytope of full dimension and that is projectively unique there is a subfield `K` of `R` of finite degree over `Q` such that, for each subfield `L` of `R`, the polytope has a realization over `L` if and only if `K <= L`.
* `least_fields_of_dim_four` : a subfield `K` of `R` is the least field of a projectively unique 4-polytope if and only if it has finite degree over `Q`, and then it is the least field of infinitely many types.
The definitions are those of `UniquePolytopes.Challenge`.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* `least_field` : SAME, for the first sentence.
* `least_fields_of_dim_four` : SAME, for the second sentence. Its second part is Theorem 1.4.
-/

namespace UniquePolytopes.Strength

open Module UniquePolytopes.Challenge

/-! ### 1. Products along walks -/

section walks

variable {N : Type} {G : SimpleGraph N}

/-- the product of the numbers `f x y` along a walk -/
def wt (f : N → N → ℝ) : ∀ {x y : N}, G.Walk x y → ℝ
  | _, _, .nil => 1
  | _, _, .cons (u := u) (v := v) _ p => f u v * wt f p

theorem wt_ne {f : N → N → ℝ} (hf : ∀ x y, G.Adj x y → f x y ≠ 0) : ∀ {x y : N} (p : G.Walk x y), wt f p ≠ 0
  | _, _, .nil => one_ne_zero
  | _, _, .cons h p => mul_ne_zero (hf _ _ h) (wt_ne hf p)

theorem wt_gauge {f f' : N → N → ℝ} {g : N → ℝ} (hg : ∀ x, g x ≠ 0) (h : ∀ x y, G.Adj x y → f' x y = g x * f x y / g y) :
    ∀ {x y : N} (p : G.Walk x y), wt f' p = g x * wt f p / g y
  | x, _, .nil => by simp only [wt]; rw [mul_one, div_self (hg x)]
  | _, _, .cons (v := v) a p => by
      simp only [wt]
      rw [h _ _ a, wt_gauge hg h p]
      have := hg v
      field_simp

theorem wt_mem {f : N → N → ℝ} (L : Subfield ℝ) (hf : ∀ x y, G.Adj x y → f x y ∈ L) : ∀ {x y : N} (p : G.Walk x y), wt f p ∈ L
  | _, _, .nil => L.one_mem
  | _, _, .cons h p => L.mul_mem (hf _ _ h) (wt_mem L hf p)

/-- the chosen walk from the root of the component of `x` to `x` -/
noncomputable def rootWalk (G : SimpleGraph N) (x : N) : G.Walk (G.connectedComponentMk x).out x :=
  (SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk x))).some

end walks

/-! ### 2. The normal form of a matrix up to factors of rows and columns -/

section normal

variable {J I : Type} (C : J → I → ℝ)

/-- a row and a column are joined if the entry is not zero -/
def gr : SimpleGraph (J ⊕ I) where
  Adj x y := match x, y with
    | .inl j, .inr i => C j i ≠ 0
    | .inr i, .inl j => C j i ≠ 0
    | _, _ => False
  symm := ⟨by rintro (j | i) (j' | i') h <;> exact h⟩
  loopless := ⟨by rintro (j | i) h <;> exact h⟩

/-- the entries, with their inverses on the way back -/
noncomputable def fl : J ⊕ I → J ⊕ I → ℝ
  | .inl j, .inr i => C j i
  | .inr i, .inl j => (C j i)⁻¹
  | _, _ => 0

noncomputable def pot (x : J ⊕ I) : ℝ := wt (fl C) (rootWalk (gr C) x)

theorem fl_ne : ∀ x y, (gr C).Adj x y → fl C x y ≠ 0 := by
  rintro (j | i) (j' | i') h
  · exact h.elim
  · exact h
  · exact inv_ne_zero h
  · exact h.elim

theorem pot_ne (x : J ⊕ I) : pot C x ≠ 0 := wt_ne (fl_ne C) _

/-- the normal form -/
noncomputable def nf (j : J) (i : I) : ℝ := pot C (.inl j) * C j i / pot C (.inr i)

variable {C}

/-- the normal form does not change if rows and columns get nonzero factors; so it lies in each field that contains the changed matrix -/
theorem nf_mem {C' : J → I → ℝ} {a : J → ℝ} {b : I → ℝ} (ha : ∀ j, a j ≠ 0) (hb : ∀ i, b i ≠ 0) (h : ∀ j i, C' j i = a j * C j i / b i)
    (L : Subfield ℝ) (hL : ∀ j i, C' j i ∈ L) (j : J) (i : I) : nf C j i ∈ L := by
  by_cases h0 : C j i = 0
  · unfold nf; rw [h0, mul_zero, zero_div]; exact L.zero_mem
  let g : J ⊕ I → ℝ := Sum.elim a b
  have hg : ∀ x, g x ≠ 0 := by rintro (j | i); exacts [ha j, hb i]
  have hf : ∀ x y, (gr C).Adj x y → fl C' x y = g x * fl C x y / g y := by
    rintro (j | i) (j' | i') h1
    · exact h1.elim
    · exact h _ _
    · show (C' j' i)⁻¹ = b i * (C j' i)⁻¹ / a j'
      rw [h]
      have := ha j'; have := hb i; have : C j' i ≠ 0 := h1
      field_simp
    · exact h1.elim
  have hm : ∀ x y, (gr C).Adj x y → fl C' x y ∈ L := by
    rintro (j | i) (j' | i') h1
    · exact h1.elim
    · exact hL _ _
    · exact L.inv_mem (hL _ _)
    · exact h1.elim
  have adj : (gr C).Adj (.inl j) (.inr i) := h0
  have comp : (gr C).connectedComponentMk (.inl j) = (gr C).connectedComponentMk (.inr i) := SimpleGraph.ConnectedComponent.sound adj.reachable
  have e1 := wt_gauge hg hf (rootWalk (gr C) (.inl j))
  have e2 := wt_gauge hg hf (rootWalk (gr C) (.inr i))
  have m1 := wt_mem L hm (rootWalk (gr C) (.inl j))
  have m2 := wt_mem L hm (rootWalk (gr C) (.inr i))
  have key : nf C j i = wt (fl C') (rootWalk (gr C) (.inl j)) * C' j i / wt (fl C') (rootWalk (gr C) (.inr i)) := by
    have co : g ((gr C).connectedComponentMk (.inl j)).out = g ((gr C).connectedComponentMk (.inr i)).out := by rw [comp]
    rw [e1, e2, h, co]
    have p1 := pot_ne C (.inr i)
    have r := hg ((gr C).connectedComponentMk (.inr i)).out
    have := ha j; have := hb i
    show pot C (.inl j) * C j i / pot C (.inr i) = _ * pot C (.inl j) / a j * _ / (_ * pot C (.inr i) / b i)
    field_simp
  rw [key]
  exact L.div_mem (L.mul_mem m1 (hL _ _)) m2

end normal

/-! ### 3. Coordinates over a subfield -/

/-- the coordinates of a vector over `L` in a basis over `L` are in `L` -/
theorem coord_mem {J : Type} [Fintype J] {d : ℕ} (L : Subfield ℝ) {x : J → ℝ × (Fin d → ℝ)} (li : LinearIndependent ℝ x)
    (hx : ∀ j, (x j).1 ∈ L ∧ ∀ k, (x j).2 k ∈ L) {y : ℝ × (Fin d → ℝ)} (hy : y.1 ∈ L ∧ ∀ k, y.2 k ∈ L) {c : J → ℝ} (h : y = ∑ j, c j • x j) (j : J) : c j ∈ L := by
  obtain ⟨π, p1, p2, p3, p4⟩ := PT4.Arith.proj_L L
  let P : ℝ →+ ℝ := AddMonoidHom.mk' π p3
  have hP : ∀ s : J → ℝ, π (∑ j, s j) = ∑ j, π (s j) := fun s => map_sum P s Finset.univ
  have e : ∑ j, π (c j) • x j = ∑ j, c j • x j := by
    rw [← h]
    refine Prod.ext ?_ (funext fun k => ?_)
    · have h1 := congrArg Prod.fst h
      simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] at h1 ⊢
      rw [← p2 _ hy.1, h1, hP]
      exact Finset.sum_congr rfl fun j _ => (p4 _ (hx j).1 _).symm
    · have h1 := congrFun (congrArg Prod.snd h) k
      simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [← p2 _ (hy.2 k), h1, hP]
      exact Finset.sum_congr rfl fun j _ => (p4 _ ((hx j).2 k) _).symm
  have := sub_eq_zero.2 e
  rw [← Finset.sum_sub_distrib] at this
  simp only [← sub_smul] at this
  have z := Fintype.linearIndependent_iff.1 li _ this j
  rw [← sub_eq_zero.1 z]; exact p1 _

/-! ### 4. The least field -/

theorem exists_rat {J I : Type} [Fintype J] [Fintype I] (y : I → J → ℝ) (l : J → ℝ) (hl : ∀ i, 0 < ∑ j, l j * y i j) :
    ∃ q : J → ℚ, ∀ i, 0 < ∑ j, (q j : ℝ) * y i j := by
  have ho : IsOpen {l : J → ℝ | ∀ i, 0 < ∑ j, l j * y i j} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
  have hd : DenseRange fun q : J → ℚ => fun j => (q j : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  exact hd.exists_mem_open ho ⟨l, hl⟩

/-- **Least field.** For each projectively unique `d`-polytope there is a real number field `K` such that, for each subfield `L` of `ℝ`, the polytope has a
realization over `L` if and only if `K ⊆ L`. -/
theorem least_field {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) (hu : ProjectivelyUnique v) :
    ∃ K : Subfield ℝ, FiniteDimensional ℚ K ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L := by
  classical
  let h : ι → ℝ × (Fin d → ℝ) := fun i => (1, v i)
  have hs : Submodule.span ℝ (Set.range h) = ⊤ := PT4.Face.hat_span hv.1
  obtain ⟨S, hS, sS, liS⟩ := exists_linearIndependent ℝ (Set.range h)
  have : Finite S := (Set.toFinite _).subset hS
  have : Fintype S := Fintype.ofFinite S
  rw [hs] at sS
  let B : Basis S ℝ (ℝ × (Fin d → ℝ)) := Basis.mk liS (by rw [Subtype.range_coe]; exact sS.ge)
  have hB : ∀ j : S, B j = j := fun j => by simp [B]
  choose β hβ using fun j : S => hS j.2
  let C : S → ι → ℝ := fun j i => B.repr (h i) j
  have hC : ∀ i, h i = ∑ j, C j i • h (β j) := fun i => by
    rw [← B.sum_repr (h i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hβ, hB]
  let K : Subfield ℝ := Subfield.closure (Set.range fun p : S × ι => nf C p.1 p.2)
  -- a realization over L gives K ≤ L
  have low : ∀ L : Subfield ℝ, HasRealizationOver v L → K ≤ L := by
    rintro L ⟨κ, _, w, hw, ⟨σ, hσ⟩, wL⟩
    obtain ⟨g, k, hk⟩ := hu κ w hw σ hσ
    rw [Subfield.closure_le]
    rintro _ ⟨⟨j, i⟩, rfl⟩
    let x : S → ℝ × (Fin d → ℝ) := fun j => (1, w (σ (β j)))
    have hx : ∀ j, g (h (β j)) = k (β j) • x j := fun j => (hk (β j)).2
    have li : LinearIndependent ℝ x := by
      have l1 : LinearIndependent ℝ fun j => g (h (β j)) := by
        have : (fun j => g (h (β j))) = g ∘ ((↑) : S → _) := by funext j; simp [hβ]
        rw [this]; exact liS.map' g.toLinearMap g.ker
      have l2 := l1.units_smul fun j => (Units.mk0 (k (β j)) (hk (β j)).1.ne')⁻¹
      convert l2 using 1
      funext j
      have aux : ∀ u : ℝˣ, (u : ℝ) = k (β j) → x j = u⁻¹ • g (h (β j)) := fun u hu => by
        rw [hx, ← hu, ← Units.smul_def, inv_smul_smul]
      exact aux _ rfl
    refine nf_mem (C := C) (C' := fun j i => k (β j) * C j i / k i) (a := fun j => k (β j)) (b := k) (fun j => (hk _).1.ne') (fun i => (hk i).1.ne')
      (fun _ _ => rfl) L (fun j i => ?_) j i
    refine coord_mem L li (fun j => ⟨L.one_mem, fun m => wL _ _⟩) (y := (1, w (σ i))) ⟨L.one_mem, fun m => wL _ _⟩ (c := fun j => k (β j) * C j i / k i) ?_ j
    have e : g (h i) = ∑ j, (C j i * k (β j)) • x j := by
      conv_lhs => rw [hC i]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hx, smul_smul]
    have e' : g (h i) = k i • ((1, w (σ i)) : ℝ × (Fin d → ℝ)) := (hk i).2
    have p := (hk i).1.ne'
    have : ((1, w (σ i)) : ℝ × (Fin d → ℝ)) = (k i)⁻¹ • g (h i) := by rw [e', smul_smul, inv_mul_cancel₀ p, one_smul]
    rw [this, e, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]; congr 1; field_simp
  -- a realization over K
  have up : ∃ w : ι → Fin d → ℝ, IsPolytope w ∧ IsCombIso v w (Equiv.refl ι) ∧ ∀ i j, w i j ∈ K := by
    have : Nonempty ι := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      have h1 := hv.1
      rw [Set.range_eq_empty, AffineSubspace.span_empty] at h1
      exact AffineSubspace.bot_ne_top ℝ _ _ h1
    let r : S → ℝ := fun j => pot C (.inl j)
    let s : ι → ℝ := fun i => pot C (.inr i)
    have hr : ∀ j, r j ≠ 0 := fun j => pot_ne C _
    have hsn : ∀ i, s i ≠ 0 := fun i => pot_ne C _
    let Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (S → ℝ) := B.equivFun.trans (LinearEquiv.piCongrRight fun j => LinearEquiv.smulOfNeZero ℝ ℝ (r j) (hr j))
    have hΘ : ∀ i j, Θ (h i) j = r j * C j i := fun i j => rfl
    let y : ι → S → ℝ := fun i => |s i|⁻¹ • Θ (h i)
    have yK : ∀ i j, y i j ∈ K := by
      intro i j
      have m : nf C j i ∈ K := Subfield.subset_closure ⟨(j, i), rfl⟩
      have : y i j = nf C j i ∨ y i j = - nf C j i := by
        show |s i|⁻¹ * (r j * C j i) = r j * C j i / s i ∨ |s i|⁻¹ * (r j * C j i) = -(r j * C j i / s i)
        rcases abs_choice (s i) with e | e
        · left; rw [e]; ring
        · right; rw [e, inv_neg]; ring
      rcases this with e | e
      · rw [e]; exact m
      · rw [e]; exact K.neg_mem m
    let Λ : (S → ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (Fin d → ℝ) ∘ₗ Θ.symm.toLinearMap
    have hΛ : ∀ i, 0 < Λ (y i) := fun i => by
      show 0 < (Θ.symm (|s i|⁻¹ • Θ (h i))).1
      rw [map_smul, LinearEquiv.symm_apply_apply]
      show 0 < |s i|⁻¹ * 1
      rw [mul_one]; exact inv_pos.2 (abs_pos.2 (hsn i))
    obtain ⟨q, hq⟩ := exists_rat y (fun j => Λ (Pi.single j 1)) fun i => by
      have : Λ (y i) = ∑ j, Λ (Pi.single j 1) * y i j := by
        conv_lhs => rw [pi_eq_sum_univ' (y i)]
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
      rw [← this]; exact hΛ i
    obtain ⟨j0, hj0⟩ : ∃ j, q j ≠ 0 := by
      by_contra hn
      push Not at hn
      obtain ⟨i⟩ := ‹Nonempty ι›
      have := hq i
      simp [hn] at this
    have card : Fintype.card S = d + 1 := by
      have := Module.finrank_eq_card_basis B
      rw [← this]; simp [add_comm]
    have card' : Fintype.card {j : S // j ≠ j0} = Fintype.card (Fin d) := by
      rw [Fintype.card_subtype_compl, card]; simp
    let e : Fin d ≃ {j : S // j ≠ j0} := (Fintype.equivOfCardEq card').symm
    let ψ : (S → ℝ) →ₗ[ℝ] ℝ × (Fin d → ℝ) :=
      LinearMap.prod (∑ j, (q j : ℝ) • LinearMap.proj j) (LinearMap.pi fun k => LinearMap.proj (e k).1)
    have hψ : ∀ z, ψ z = (∑ j, (q j : ℝ) * z j, fun k => z (e k).1) := fun z => by
      refine Prod.ext ?_ rfl
      simp [ψ, LinearMap.sum_apply]
    have inj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      rw [hψ] at hz
      have h1 := congrArg Prod.fst hz
      have h2 := congrArg Prod.snd hz
      have h3 : ∀ j, j ≠ j0 → z j = 0 := fun j hj => by
        have := congrFun h2 (e.symm ⟨j, hj⟩)
        simpa using this
      simp only [Prod.fst_zero] at h1
      rw [Finset.sum_eq_single j0 (fun j _ hj => by rw [h3 j hj, mul_zero]) (fun hn => absurd (Finset.mem_univ _) hn)] at h1
      funext j
      by_cases hj : j = j0
      · rw [hj]; exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hj0)
      · exact h3 j hj
    let Ψ := LinearEquiv.ofInjectiveOfFinrankEq ψ inj (by simp [card, add_comm])
    have hΨ : ∀ z, Ψ z = ψ z := fun z => rfl
    let H : ι → ℝ := fun i => ∑ j, (q j : ℝ) * y i j
    let w : ι → Fin d → ℝ := fun i k => y i (e k).1 / H i
    have pr : IsProjIso v w (Equiv.refl ι) := by
      refine ⟨Θ.trans Ψ, fun i => |s i| * H i, fun i => ⟨mul_pos (abs_pos.2 (hsn i)) (hq i), ?_⟩⟩
      have a0 : |s i| ≠ 0 := abs_ne_zero.2 (hsn i)
      have e1 : Θ (h i) = |s i| • y i := by
        show _ = |s i| • (|s i|⁻¹ • Θ (h i)); rw [smul_smul, mul_inv_cancel₀ a0, one_smul]
      show Ψ (Θ (h i)) = _
      rw [e1, map_smul, hΨ, hψ, mul_smul]
      congr 1
      have p := (hq i).ne'
      refine Prod.ext ?_ (funext fun k => ?_)
      · show _ = H i * 1; rw [mul_one]
      · show y i (e k).1 = H i * (y i (e k).1 / H i)
        have p' : H i ≠ 0 := p
        rw [mul_div_cancel₀ _ p']
    have HK : ∀ i, H i ∈ K := fun i => K.sum_mem fun j _ => K.mul_mem (SubfieldClass.ratCast_mem K _) (yK i j)
    exact ⟨w, PT4.Face.proj_polytope hv pr, PT4.PapLay.proj_comb pr, fun i k => K.div_mem (yK _ _) (HK i)⟩
  obtain ⟨w, w1, w2, w3⟩ := up
  refine ⟨K, ?_, fun L => ⟨low L, fun hL => ⟨ι, inferInstance, w, w1, ⟨_, w2⟩, fun i j => hL (w3 i j)⟩⟩⟩
  obtain ⟨a, a1, a2, a3⟩ := (PT4.Gf.near_poly v hv).alg
  obtain ⟨L, l1, l2⟩ := PT4.Gf.fin_field a a1
  exact l2 K (low L ⟨ι, inferInstance, fun i k => a (i, k), a2, ⟨_, a3⟩, fun i k => l1 _⟩)

/-- the least fields of projectively unique `4`-polytopes are exactly the real number fields, and each of them occurs for infinitely many types -/
theorem least_fields_of_dim_four (K : Subfield ℝ) :
    ((∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) ↔ FiniteDimensional ℚ K) ∧
    (FiniteDimensional ℚ K → InfinitelyManyTypes (d := 4) fun v => ProjectivelyUnique v ∧ ∀ L : Subfield ℝ, HasRealizationOver v L ↔ K ≤ L) := by
  refine ⟨⟨?_, fun hK => ?_⟩, fun hK => thm_field K hK⟩
  · rintro ⟨ι, _, v, hv, hu, h⟩
    obtain ⟨K', f, h'⟩ := least_field v hv hu
    have : K = K' := le_antisymm ((h K').1 ((h' K').2 le_rfl)) ((h' K).1 ((h K).2 le_rfl))
    rw [this]; exact f
  · obtain ⟨V, fV, v, h, -⟩ := thm_field K hK
    exact ⟨V 0, fV 0, v 0, (h 0).1, (h 0).2.1, (h 0).2.2⟩

end UniquePolytopes.Strength

#print axioms UniquePolytopes.Strength.least_field
#print axioms UniquePolytopes.Strength.least_fields_of_dim_four
