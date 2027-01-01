/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Nineteen.Main
public import Library.Nineteen.Sides
public import Library.Nineteen.Dimension
public import Library.Nineteen.Faces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Nineteen.Facets: the convex 4-polytope with these 26 facets on 19 vertices exists and is projectively unique.
SOURCE: a longer proof in words that is not in this repository, the theorem.
HAND PROOF. Take the configuration x_v, h_f of `model_box` and the affine polytope p of `PU6.affine_faces`. Faces of p are the zero sets Z of the forms H >= 0 on the x_v, and
dim aff p(Z) + 1 is the rank of x(Z) (`rank_dim`). Let Z have dimension 3, so rank 4: choose a < b < c < d in Z with independent vectors. If they lie in no listed facet, the side test
(`ch_all`) gives H = 0, so Z is everything and has rank 5, a contradiction. If they lie in the listed facet f, then H and h_f both vanish on a subspace of dimension 4, so
H = r h_f, r is not 0, and Z is the facet f. Conversely the zero set of h_f is a face; it holds four independent vectors (`rk_all`) and is not of rank 5, since h_f is not 0.
Projective uniqueness is `unique19`.
FIDELITY. `r19` has no hypothesis. IsPolytope, IsFace, ProjectivelyUnique are the definitions of Library.DimSix.Main. A facet is a face whose affine hull has dimension 3. The third part says that the
facets are exactly the 26 sets of the table `Tab19`, which is the printed list of the source with vertices 0, .., 18. Not stated: f-vector, 2-faces, symmetry group.
-/

open Module Matrix
namespace PT4
namespace R19
open T21

theorem dual_vec (H : Dual ℝ E5) : ∃ u : E5, ∀ y, H y = u ⬝ᵥ y := by
  refine ⟨fun i => H (fun j => if i = j then 1 else 0), fun y => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ H y]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

/-- the points times 2^96 -/
noncomputable def big (z : ℕ → ℝ) (v i : ℕ) : ℝ := (75557863725914323419136 * 1048576) * (((co PC v i).1 : ℝ) * z (co PC v i).2)

theorem uu_ok : ((List.range 19).all fun v => (List.range 5).all fun i => decide ((iv v i).m = (co PC v i).1 * Fx.gz XX (co PC v i).2 * 1048576) &&
    decide ((iv v i).r = |(co PC v i).1| * Fx.gz NN (co PC v i).2 * 65536)) = true := by decide +kernel
theorem out_ok : (UU.all fun r => decide (r.length = 5)) = true ∧ (PC.all fun r => decide (r.length = 5)) = true := by constructor <;> decide +kernel

section
variable {z : ℕ → ℝ}
theorem in_iv (hz : ∀ i, |z i - Fx.gz XX i / ((75557863725914323419136 : ℤ) : ℝ)| ≤ Fx.gz NN i * ((65536 : ℤ) : ℝ) / (((1048576 : ℤ) : ℝ) * ((75557863725914323419136 : ℤ) : ℝ)))
    {v : ℕ} (hv : v < 19) (i : ℕ) : In (big z v i) (iv v i) := by
  by_cases hi : i < 5
  · have h := List.all_eq_true.mp (List.all_eq_true.mp uu_ok v (List.mem_range.mpr hv)) i (List.mem_range.mpr hi)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    unfold In big
    rw [h.1, h.2]
    set c := (co PC v i).1
    set j := (co PC v i).2
    have k := hz j
    push_cast at k ⊢
    have e : (75557863725914323419136 * 1048576 : ℝ) * (c * z j) - c * Fx.gz XX j * 1048576 = c * ((z j - Fx.gz XX j / 75557863725914323419136) * (75557863725914323419136 * 1048576)) := by
      ring
    rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 75557863725914323419136 * 1048576)]
    have k2 := mul_le_mul_of_nonneg_right k (by norm_num : (0 : ℝ) ≤ 75557863725914323419136 * 1048576)
    have k3 := mul_le_mul_of_nonneg_left k2 (abs_nonneg (c : ℝ))
    refine k3.trans (le_of_eq ?_)
    ring
  · have a1 : ∀ r ∈ UU, r.length = 5 := by simpa using List.all_eq_true.mp out_ok.1
    have a2 : ∀ r ∈ PC, r.length = 5 := by simpa using List.all_eq_true.mp out_ok.2
    have b1 : iv v i = ⟨0, 0⟩ := by
      unfold iv
      by_cases h : v < UU.length
      · exact List.getD_eq_default _ _ (by rw [List.getD_eq_getElem _ _ h, a1 _ (List.getElem_mem h)]; omega)
      · rw [List.getD_eq_default UU [] (by omega)]; rfl
    have b2 : co PC v i = (0, 0) := by
      unfold co
      by_cases h : v < PC.length
      · exact List.getD_eq_default _ _ (by rw [List.getD_eq_getElem _ _ h, a2 _ (List.getElem_mem h)]; omega)
      · rw [List.getD_eq_default PC [] (by omega)]; rfl
    unfold In big; rw [b1, b2]; simp

theorem big_dot (u : E5) (v : ℕ) : (fun i : Fin 5 => big z v i) ⬝ᵥ u = (75557863725914323419136 * 1048576) * (u ⬝ᵥ xv z v) := by
  unfold big xv dotProduct
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem ch_one {a b c d : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < 19) : one a b c d = true := by
  have h := ch_all h1 (show b < 19 by omega)
  unfold ch2 at h
  have h := List.all_eq_true.mp h c (List.mem_range.mpr (by omega))
  rw [show Nat.ble c b = false by rw [← Bool.not_eq_true, Nat.ble_eq]; omega] at h
  have h := List.all_eq_true.mp h d (List.mem_range.mpr h4)
  rwa [show Nat.ble d c = false by rw [← Bool.not_eq_true, Nat.ble_eq]; omega] at h

/-- four vertices in no listed facet: a form that is 0 on them and >= 0 on all points is 0 -/
theorem form_zero (hz : ∀ i, |z i - Fx.gz XX i / ((75557863725914323419136 : ℤ) : ℝ)| ≤ Fx.gz NN i * ((65536 : ℤ) : ℝ) / (((1048576 : ℤ) : ℝ) * ((75557863725914323419136 : ℤ) : ℝ)))
    {a b c d : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < 19) {u : E5} (hu : ∀ v < 19, 0 ≤ u ⬝ᵥ xv z v)
    (ka : u ⬝ᵥ xv z a = 0) (kb : u ⬝ᵥ xv z b = 0) (kc : u ⬝ᵥ xv z c = 0) (kd : u ⬝ᵥ xv z d = 0) :
    u = 0 ∨ ∃ f < 26, inc f a = true ∧ inc f b = true ∧ inc f c = true ∧ inc f d = true := by
  have h := ch_one h1 h2 h3 h4
  unfold one at h
  cases e : Nat.beq (cd a b c d) 0 with
  | true =>
    rw [e] at h
    right
    obtain ⟨f, hf, k⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at k
    exact ⟨f, List.mem_range.mp hf, k.1, k.2.1, k.2.2.1, k.2.2.2⟩
  | false =>
    rw [e] at h
    left
    have h' := h
    simp only [Bool.cond_false, Bool.and_eq_true] at h'
    obtain ⟨p1, p2⟩ := h'
    unfold ip at p1
    unfold im at p2
    rw [decide_eq_true_eq] at p1 p2
    by_cases hp : (cd a b c d - 1) / 19 < 19
    · have hq : (cd a b c d - 1) % 19 < 19 := Nat.mod_lt _ (by norm_num)
      have ia := in_iv hz (show a < 19 by omega)
      have ib := in_iv hz (show b < 19 by omega)
      have ic := in_iv hz (show c < 19 by omega)
      have id := in_iv hz h4
      have z0 : ∀ v, u ⬝ᵥ xv z v = 0 → (fun i : Fin 5 => big z v i) ⬝ᵥ u = 0 := fun v k => by rw [big_dot, k, mul_zero]
      have z1 : ∀ v < 19, 0 ≤ (fun i : Fin 5 => big z v i) ⬝ᵥ u := fun v k => by rw [big_dot]; exact mul_nonneg (by norm_num) (hu v k)
      exact side (z0 a ka) (z0 b kb) (z0 c kc) (z0 d kd) (z1 _ hp) (z1 _ hq) ((in_D5 ia ib ic id (in_iv hz hp)).pos p1) ((in_D5 ia ib ic id (in_iv hz hq)).neg p2)
    · exfalso
      have b1 : iv ((cd a b c d - 1) / 19) = fun _ => ⟨0, 0⟩ := by
        funext i
        unfold iv
        rw [List.getD_eq_default UU [] (by have : UU.length = 19 := by decide +kernel
                                           omega)]; rfl
      rw [b1] at p1
      have k0 : In (D5 (big z a) (big z b) (big z c) (big z d) (fun _ => 0)) _ := in_D5 (in_iv hz (show a < 19 by omega)) (in_iv hz (show b < 19 by omega))
        (in_iv hz (show c < 19 by omega)) (in_iv hz h4) (E := fun _ => ⟨0, 0⟩) (fun i => by unfold In; simp)
      have := k0.pos p1
      unfold D5 at this
      simp at this
end

/-- **the theorem** -/
theorem r19 : ∃ p : Fin 19 → Fin 4 → ℝ, PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p ∧
    ∀ Z : Set (Fin 19), (PU6.IsFace p Z ∧ finrank ℝ (vectorSpan ℝ (p '' Z)) = 3) ↔ ∃ f < 26, ∀ v : Fin 19, v ∈ Z ↔ (v : ℕ) ∈ Tab19.getD f [] := by
  classical
  obtain ⟨z, hz, R⟩ := model_box
  obtain ⟨p, h1, h2, h3, h4⟩ := PU6.affine_faces (d := 4) (by simp) (fun v : Fin 19 => xv z v) (hpoly R) (hpu unique19 R)
  refine ⟨p, h1, h2, fun Z => ?_⟩
  have dl0 : ∀ u y : E5, HubN.dl u y = u ⬝ᵥ y := fun u y => HubN.dl_apply u y
  have top5 : finrank ℝ (Submodule.span ℝ (Set.range fun v : Fin 19 => xv z v)) = 5 := by rw [span_top R, finrank_top]; simp
  have rk : Z.Nonempty → finrank ℝ (Submodule.span ℝ ((fun v : Fin 19 => xv z v) '' Z)) = finrank ℝ (vectorSpan ℝ (p '' Z)) + 1 := fun h => by rw [← h4 Z, rank_dim p Z h]
  have mm : ∀ f (v : Fin 19), inc f v = true → (v : ℕ) ∈ Tab19.getD f [] := fun f v h => by
    unfold inc at h; rw [Bool.and_eq_true] at h; exact List.contains_iff_mem.mp h.2
  have hF : ∀ f < 26, ∀ v : Fin 19, 0 ≤ hf z f ⬝ᵥ xv z v ∧ (hf z f ⬝ᵥ xv z v = 0 ↔ (v : ℕ) ∈ Tab19.getD f []) := fun f hf v => by
    have := R f (List.mem_range.mpr hf) v v.2
    exact ⟨this.1, by rw [this.2, List.contains_iff_mem]⟩
  have off : ∀ f < 26, ∃ v : Fin 19, (v : ℕ) ∉ Tab19.getD f [] := by decide +kernel
  constructor
  · rintro ⟨hZ, hd⟩
    have hne : Z.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, Set.image_empty, vectorSpan_empty, finrank_bot] at hd
      omega
    have r4 := rk hne
    rw [hd] at r4
    obtain ⟨H, k1, k2⟩ := (h3 Z).mp hZ
    obtain ⟨u, hu⟩ := dual_vec H
    have mZ : ∀ v : Fin 19, v ∈ Z ↔ u ⬝ᵥ xv z v = 0 := fun v => by rw [k2]; show H _ = 0 ↔ _; rw [hu]
    have hu0 : ∀ v < 19, 0 ≤ u ⬝ᵥ xv z v := fun v hv => by have := k1 ⟨v, hv⟩; rwa [hu] at this
    have une : u ≠ 0 := by
      rintro rfl
      have : Z = Set.univ := Set.eq_univ_of_forall fun v => (mZ v).mpr (zero_dotProduct _)
      rw [this, Set.image_univ, top5] at r4
      omega
    obtain ⟨g, g1, g2, g3⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun v : Fin 19 => xv z v) '' Z)
    choose w w1 w2 using g1
    have winj : Function.Injective w := fun i j h => g3.injective (by rw [← w2 i, ← w2 j, h])
    have wc : (Finset.univ.image w).card = 4 := by rw [Finset.card_image_of_injective _ winj, Finset.card_univ, Fintype.card_fin]; exact r4
    let o := (Finset.univ.image w).orderEmbOfFin wc
    have oZ : ∀ i, u ⬝ᵥ xv z (o i) = 0 := fun i => by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ wc i)
      exact (mZ _).mp (hj ▸ w1 j)
    have ow : ∀ j, ∃ i, o i = w j := fun j => by
      have : w j ∈ Set.range o := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      exact this
    have lt : ∀ i j : Fin 4, i < j → (o i : ℕ) < o j := fun i j h => (o.strictMono h : o i < o j)
    rcases form_zero hz (lt 0 1 (by decide)) (lt 1 2 (by decide)) (lt 2 3 (by decide)) (o 3).2 hu0 (oZ 0) (oZ 1) (oZ 2) (oZ 3) with h0 | ⟨f, hf26, ha, hb, hc, hd'⟩
    · exact absurd h0 une
    · refine ⟨f, hf26, ?_⟩
      have of0 : ∀ i, hf z f ⬝ᵥ xv z (o i) = 0 := fun i => by
        refine ((hF f hf26 (o i)).2).mpr (mm f (o i) ?_)
        fin_cases i
        exacts [ha, hb, hc, hd']
      let W := Submodule.span ℝ ((fun v : Fin 19 => xv z v) '' Z)
      have an : ∀ u' : E5, (∀ i, u' ⬝ᵥ xv z (o i) = 0) → HubN.dl u' ∈ W.dualAnnihilator := fun u' h => by
        rw [Submodule.mem_dualAnnihilator]
        intro y hy
        replace hy : y ∈ Submodule.span ℝ (Set.range g) := by rw [g2]; exact hy
        refine Submodule.span_induction (p := fun y _ => HubN.dl u' y = 0) ?_ (map_zero _) (fun a b _ _ e1 e2 => by rw [map_add, e1, e2, add_zero])
          (fun c a _ e1 => by rw [map_smul, e1, smul_zero]) hy
        rintro _ ⟨j, rfl⟩
        obtain ⟨i, hi⟩ := ow j
        rw [dl0, ← w2 j, ← hi]; exact h i
      have r1 : finrank ℝ W.dualAnnihilator = 1 := by
        have := Subspace.finrank_add_finrank_dualAnnihilator_eq W
        have r4' : finrank ℝ W = 4 := r4
        rw [r4'] at this
        simp at this
        omega
      obtain ⟨v0, hv0⟩ := off f hf26
      have hfne : (⟨HubN.dl (hf z f), an _ of0⟩ : W.dualAnnihilator) ≠ 0 := fun h => by
        have h' : HubN.dl (hf z f) = 0 := congrArg Subtype.val h
        have := LinearMap.congr_fun h' (xv z v0)
        rw [dl0] at this
        exact hv0 (((hF f hf26 v0).2).mp this)
      obtain ⟨r, hr⟩ : ∃ r : ℝ, r • (⟨HubN.dl (hf z f), an _ of0⟩ : W.dualAnnihilator) = ⟨HubN.dl u, an u oZ⟩ :=
        (finrank_eq_one_iff_of_nonzero' (⟨HubN.dl (hf z f), an _ of0⟩ : W.dualAnnihilator) hfne).mp r1 _
      have hr' : ∀ y, r * (hf z f ⬝ᵥ y) = u ⬝ᵥ y := fun y => by
        have := LinearMap.congr_fun (congrArg Subtype.val hr) y
        rw [← dl0 u, ← this]
        show _ = r * HubN.dl (hf z f) y
        rw [dl0]
      have rne : r ≠ 0 := by
        rintro rfl
        apply une
        funext i
        have := hr' (Pi.single i 1)
        rw [zero_mul, dotProduct_single, mul_one] at this
        exact this.symm
      intro v
      rw [mZ, ← hr', mul_eq_zero, or_iff_right rne]
      exact (hF f hf26 v).2
  · rintro ⟨f, hf26, hZ⟩
    have hface : PU6.IsFace p Z := by
      refine (h3 Z).mpr ⟨HubN.dl (hf z f), fun v => by rw [dl0]; exact (hF f hf26 v).1, ?_⟩
      ext v
      rw [hZ]
      show _ ↔ HubN.dl (hf z f) (xv z v) = 0
      rw [dl0]; exact (hF f hf26 v).2.symm
    refine ⟨hface, ?_⟩
    have hk := List.all_eq_true.mp rk_all f (List.mem_range.mpr hf26)
    rcases hR : RR.getD f (0, 0, 0, 0, 0) with ⟨a, b, c, d, e⟩
    rw [hR] at hk
    simp only [Bool.and_eq_true] at hk
    obtain ⟨ka, kb, kc, kd, ke⟩ := hk
    unfold ip at ke
    rw [decide_eq_true_eq] at ke
    have lt19 : ∀ v, inc f v = true → v < 19 := by
      intro v hv
      unfold inc at hv
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv
      exact hv.1.2
    have e19 : e < 19 := by
      have t : ∀ f < 26, (RR.getD f (0, 0, 0, 0, 0)).2.2.2.2 < 19 := by decide +kernel
      have := t f hf26
      rwa [hR] at this
    have kp := (in_D5 (in_iv hz (lt19 a ka)) (in_iv hz (lt19 b kb)) (in_iv hz (lt19 c kc)) (in_iv hz (lt19 d kd)) (in_iv hz e19)).pos ke
    have li := (rows_indep kp.ne').comp (Fin.castSucc : Fin 4 → Fin 5) (Fin.castSucc_injective 4)
    have c4 := finrank_span_eq_card li
    rw [Fintype.card_fin] at c4
    have inW : ∀ v, inc f v = true → (fun i : Fin 5 => big z v i) ∈ Submodule.span ℝ ((fun v : Fin 19 => xv z v) '' Z) := fun v hv => by
      have e : (fun i : Fin 5 => big z v i) = ((75557863725914323419136 * 1048576 : ℝ)) • xv z v := rfl
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨v, lt19 v hv⟩, (hZ _).mpr (mm f ⟨v, lt19 v hv⟩ hv), rfl⟩)
    have le1 : Submodule.span ℝ (Set.range ((mat5 (big z a) (big z b) (big z c) (big z d) (big z e)) ∘ (Fin.castSucc : Fin 4 → Fin 5))) ≤
        Submodule.span ℝ ((fun v : Fin 19 => xv z v) '' Z) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [inW a ka, inW b kb, inW c kc, inW d kd]
    have g4 := Submodule.finrank_mono le1
    rw [c4] at g4
    have l5 : finrank ℝ (Submodule.span ℝ ((fun v : Fin 19 => xv z v) '' Z)) < 5 := by
      have : Submodule.span ℝ ((fun v : Fin 19 => xv z v) '' Z) ≠ ⊤ := by
        intro ht
        obtain ⟨v0, hv0⟩ := off f hf26
        have : Submodule.span ℝ ((fun v : Fin 19 => xv z v) '' Z) ≤ LinearMap.ker (HubN.dl (hf z f)) := by
          rw [Submodule.span_le]
          rintro _ ⟨v, hv, rfl⟩
          show HubN.dl (hf z f) (xv z v) = 0
          rw [dl0]; exact ((hF f hf26 v).2).mpr ((hZ v).mp hv)
        rw [ht] at this
        have h0 : HubN.dl (hf z f) (xv z v0) = 0 := this Submodule.mem_top
        rw [dl0] at h0
        exact hv0 (((hF f hf26 v0).2).mp h0)
      have := Submodule.finrank_lt this
      simpa using this
    have e1 := rk ⟨⟨a, lt19 a ka⟩, (hZ _).mpr (mm f ⟨a, lt19 a ka⟩ ka)⟩
    have e2 := g4.trans_eq e1
    have e3 := e1.symm.trans_lt l5
    omega

end R19
end PT4
