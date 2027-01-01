/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DimSix.Main

@[expose] public section

/-!
# Hand proof and fidelity statement

The signs of the determinants of the vectors (1, v_i) fix the faces of a polytope. This is well known. It is a step of the proof of the theorem of Alon in `Library/SignPatterns/AlonBound.lean`.

=== HAND PROOF
extreme. Let the vectors x_i span the space E, let H be a linear form with H(x_i) ≥ 0 for all i, and let H(x_j) > 0. If the zeros x_i of H do not span the kernel of H, there is a linear form M that is 0 at these x_i and not 0 at some u in the kernel. Subtract a multiple of H, so that M(x_j) = 0; M is still not 0 at u, so M(x_i) ≠ 0 for some i, and after a change of the sign M(x_i) < 0 for some i. Let t ≥ 0 be the least value of H(x_i)/(-M(x_i)) for the i with M(x_i) < 0. Then H + tM is nonnegative at all x_i, it is 0 where H is 0, it has a further zero, and it has the value H(x_j) > 0 at x_j. Repeat this. The number of the zeros grows, so it ends with a form H_1 whose zeros x_i span its kernel.

transfer. Let the x_i be in a space of dimension n + 1, with the determinants det(x_{s(0)}, ..., x_{s(n)}), and let the determinants of the vectors x'_i have the same signs. Let H ≥ 0 at all x_i and H(x_j) > 0. Take H_1 from `extreme` and choose n linearly independent zeros x_{s(1)}, ..., x_{s(n)} of H_1. They span the kernel of H_1. The linear form y ↦ Δ(y) = det(y, x_{s(1)}, ..., x_{s(n)}) is 0 on this kernel and not 0 at x_j. So Δ(y) = H_1(y) Δ(x_j)/H_1(x_j). Let Δ' be the form of the x'_i with the same indices. The numbers Δ'(x'_i) have the signs of the Δ(x_i). So the form K_j = Δ'(x'_j) Δ' has at x'_i the sign of Δ(x_j) Δ(x_i), and this is the sign of H_1(x_i). So K_j ≥ 0 at all x'_i, K_j(x'_i) = 0 if H(x_i) = 0, and K_j(x'_j) > 0. The sum of the K_j over all j with H(x_j) > 0 is nonnegative at all x'_i and is 0 at x'_i exactly if H(x_i) = 0.

span_lift. If the points v_i span R^d affinely, the vectors (1, v_i) span R^(d+1): a linear form that is 0 at all (1, v_i) gives an affine function that is 0 at all v_i, so it is 0 everywhere.

face_of_signs. A face of v is the set of the zeros of an affine function that is nonnegative at all v_i, that is, of a linear form that is nonnegative at all (1, v_i). Use `transfer`.

=== STATEMENTS AND FIDELITY
* face_of_signs : let v and w be two families of N points of R^d, let the v_i span R^d affinely, and let det((1, v_{s(0)}), ..., (1, v_{s(d)})) and the same determinant for w have the same sign (negative, zero or positive) for each list s of d + 1 indices. Then each set of indices that is a face of v is a face of w. Faces are those of the library, `PU6.IsFace`: the set of the i where an affine function that is nonnegative at all points is 0.
* lift p : the vector (1, p). firstRow t y : the determinant with the rows y and t. extreme, transfer, span_lift, dual_lift : the steps above.
No statement of this file is in the paper. No hypothesis from the literature is used.
-/

set_option autoImplicit false

namespace SignPatterns

open Module

section forms

variable {I : Type} [Fintype I] {n : ℕ}

/-- The determinant with the first row `y` and the other rows `t`, as a linear form in `y`. -/
noncomputable def firstRow (t : Fin n → Fin (n + 1) → ℝ) : Dual ℝ (Fin (n + 1) → ℝ) :=
  (Matrix.detRowAlternating (R := ℝ) (n := Fin (n + 1))).toMultilinearMap.toLinearMap (Fin.cons 0 t) 0

theorem firstRow_apply (t : Fin n → Fin (n + 1) → ℝ) (y : Fin (n + 1) → ℝ) :
    firstRow t y = Matrix.det (Matrix.of (Fin.cons y t : Fin (n + 1) → Fin (n + 1) → ℝ)) := by
  show Matrix.detRowAlternating (Function.update (Fin.cons 0 t : Fin (n + 1) → Fin (n + 1) → ℝ) 0 y) = _
  rw [Fin.update_cons_zero]
  rfl

/-- A form that is nonnegative on the family can be moved until its zeros span a hyperplane. It keeps its zeros and it stays positive at one given vector. -/
theorem extreme {E : Type} [AddCommGroup E] [Module ℝ E] (x : I → E) (span : Submodule.span ℝ (Set.range x) = ⊤) (j : I) :
    ∀ (k : ℕ) (H : Dual ℝ E), Nat.card {i // H (x i) ≠ 0} ≤ k → (∀ i, 0 ≤ H (x i)) → 0 < H (x j) →
      ∃ H1 : Dual ℝ E, (∀ i, 0 ≤ H1 (x i)) ∧ (∀ i, H (x i) = 0 → H1 (x i) = 0) ∧ 0 < H1 (x j) ∧
        LinearMap.ker H1 ≤ Submodule.span ℝ (Set.range fun i : {i // H1 (x i) = 0} => x i.1) := by
  classical
  intro k
  induction k with
  | zero =>
    intro H hk _ hj
    have : Nonempty {i // H (x i) ≠ 0} := ⟨⟨j, hj.ne'⟩⟩
    exact absurd (Nat.card_pos (α := {i // H (x i) ≠ 0})) (by omega)
  | succ k ih =>
    intro H hk h0 hj
    by_cases hc : LinearMap.ker H ≤ Submodule.span ℝ (Set.range fun i : {i // H (x i) = 0} => x i.1)
    · exact ⟨H, h0, fun _ h => h, hj, hc⟩
    obtain ⟨u, hu1, hu2⟩ := IsConcreteLE.not_le_iff_exists.1 hc
    obtain ⟨M, hM1, hM2⟩ := Submodule.exists_le_ker_of_notMem hu2
    -- a form that is 0 at the zeros of H and at x j, and not 0
    let M1 : Dual ℝ E := M - (M (x j) / H (x j)) • H
    have a1 : ∀ y, M1 y = M y - M (x j) / H (x j) * H y := fun y => rfl
    have a2 : M1 (x j) = 0 := by rw [a1, div_mul_cancel₀ _ hj.ne', sub_self]
    have a3 : ∀ i, H (x i) = 0 → M1 (x i) = 0 := fun i hi => by
      have : M (x i) = 0 := LinearMap.mem_ker.1 (hM2 (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩))
      rw [a1, hi, this, mul_zero, sub_zero]
    have a4 : ∃ i, M1 (x i) ≠ 0 := by
      by_contra h
      push Not at h
      have h1 : M1 = 0 := by
        refine LinearMap.ext_on_range span fun i => ?_
        rw [h i]; rfl
      have h2 := a1 u
      rw [LinearMap.mem_ker.1 hu1, mul_zero, sub_zero, h1] at h2
      exact hM1 h2.symm
    obtain ⟨M2, b2, b3, i1, b4⟩ : ∃ M2 : Dual ℝ E, M2 (x j) = 0 ∧ (∀ i, H (x i) = 0 → M2 (x i) = 0) ∧ ∃ i, M2 (x i) < 0 := by
      obtain ⟨i, hi⟩ := a4
      rcases lt_or_gt_of_ne hi with h | h
      · exact ⟨M1, a2, a3, i, h⟩
      · refine ⟨-M1, by simp [a2], fun i hi => by simp [a3 i hi], i, by simpa using h⟩
    obtain ⟨i0, c1, c2⟩ := Finset.exists_min_image (Finset.univ.filter fun i => M2 (x i) < 0) (fun i => H (x i) / -M2 (x i)) ⟨i1, by simpa using b4⟩
    have c1' : M2 (x i0) < 0 := (Finset.mem_filter.1 c1).2
    set t : ℝ := H (x i0) / -M2 (x i0) with ht
    have t0 : 0 ≤ t := div_nonneg (h0 _) (by linarith)
    let H2 : Dual ℝ E := H + t • M2
    have d1 : ∀ y, H2 y = H y + t * M2 y := fun y => rfl
    have d2 : ∀ i, 0 ≤ H2 (x i) := by
      intro i
      rw [d1]
      rcases lt_or_ge (M2 (x i)) 0 with h | h
      · have h1 := c2 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        rw [le_div_iff₀ (by linarith)] at h1
        linarith
      · exact add_nonneg (h0 i) (mul_nonneg t0 h)
    have d3 : ∀ i, H (x i) = 0 → H2 (x i) = 0 := fun i hi => by rw [d1, hi, b3 i hi, mul_zero, add_zero]
    have d4 : H2 (x i0) = 0 := by
      rw [d1, ht]
      have : M2 (x i0) ≠ 0 := c1'.ne
      field_simp
      ring
    have d5 : 0 < H2 (x j) := by rw [d1, b2, mul_zero, add_zero]; exact hj
    have d6 : Nat.card {i // H2 (x i) ≠ 0} < Nat.card {i // H (x i) ≠ 0} := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      refine Fintype.card_lt_of_injective_of_notMem (fun i : {i // H2 (x i) ≠ 0} => (⟨i.1, fun h => i.2 (d3 _ h)⟩ : {i // H (x i) ≠ 0}))
        (fun a b h => Subtype.ext (congrArg (fun z : {i // H (x i) ≠ 0} => z.1) h)) (b := ⟨i0, fun h => c1'.ne (b3 _ h)⟩) ?_
      rintro ⟨a, ha⟩
      exact a.2 (by rw [show a.1 = i0 from congrArg (fun z : {i // H (x i) ≠ 0} => z.1) ha]; exact d4)
    obtain ⟨H1, e1, e2, e3, e4⟩ := ih H2 (by omega) d2 d5
    exact ⟨H1, e1, fun i hi => e2 i (d3 i hi), e3, e4⟩

/-- The signs of the determinants decide at which vectors a nonnegative form vanishes. -/
theorem transfer (x x' : I → Fin (n + 1) → ℝ) (span : Submodule.span ℝ (Set.range x) = ⊤)
    (h : ∀ s : Fin (n + 1) → I, SignType.sign (Matrix.det (Matrix.of fun r => x (s r))) = SignType.sign (Matrix.det (Matrix.of fun r => x' (s r))))
    (H : Dual ℝ (Fin (n + 1) → ℝ)) (h0 : ∀ i, 0 ≤ H (x i)) :
    ∃ H' : Dual ℝ (Fin (n + 1) → ℝ), ∀ i, 0 ≤ H' (x' i) ∧ (H' (x' i) = 0 ↔ H (x i) = 0) := by
  classical
  have step : ∀ j, ∃ K : Dual ℝ (Fin (n + 1) → ℝ), 0 < H (x j) → (∀ i, 0 ≤ K (x' i)) ∧ (∀ i, H (x i) = 0 → K (x' i) = 0) ∧ 0 < K (x' j) := by
    intro j
    by_cases hj : 0 < H (x j)
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    obtain ⟨H1, e1, e2, e3, e4⟩ := extreme x span j _ H le_rfl h0 hj
    obtain ⟨κ, a, ha, sp, li⟩ := exists_linearIndependent' ℝ fun i : {i // H1 (x i) = 0} => x i.1
    have ker_eq : LinearMap.ker H1 = Submodule.span ℝ (Set.range ((fun i : {i // H1 (x i) = 0} => x i.1) ∘ a)) := by
      rw [sp]
      refine le_antisymm e4 (Submodule.span_le.2 ?_)
      rintro _ ⟨i, rfl⟩
      exact i.2
    have : Finite κ := Finite.of_injective a ha
    have : Fintype κ := Fintype.ofFinite κ
    have hκ : Fintype.card κ = n := by
      have h1 := finrank_span_eq_card li
      rw [← ker_eq] at h1
      have h2 : LinearMap.range H1 = ⊤ := LinearMap.range_eq_top.2 (LinearMap.surjective (fun h => by rw [h] at e3; exact lt_irrefl _ e3))
      have h3 := LinearMap.finrank_range_add_finrank_ker H1
      rw [h2, finrank_top, finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, h1] at h3
      omega
    let f : Fin n ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
    let s : Fin n → I := fun r => (a (f r)).1
    have li' : LinearIndependent ℝ (x ∘ s) := li.comp f f.injective
    have sp' : Submodule.span ℝ (Set.range (x ∘ s)) = LinearMap.ker H1 := by
      rw [ker_eq]
      congr 1
      exact f.surjective.range_comp ((fun i : {i // H1 (x i) = 0} => x i.1) ∘ a)
    let Δ := firstRow (x ∘ s)
    let Δ' := firstRow (x' ∘ s)
    have sgn : ∀ i, SignType.sign (Δ (x i)) = SignType.sign (Δ' (x' i)) := by
      intro i
      have h1 := h (Fin.cons i s)
      have h2 : ∀ z : I → Fin (n + 1) → ℝ, (fun r => z ((Fin.cons i s : Fin (n + 1) → I) r)) = Fin.cons (z i) (z ∘ s) := by
        intro z; funext r
        refine Fin.cases ?_ (fun r => ?_) r
        · rfl
        · rfl
      rw [h2 x, h2 x'] at h1
      simp only [Δ, Δ', firstRow_apply]
      exact h1
    have zero : ∀ y, H1 y = 0 → Δ y = 0 := by
      intro y hy
      have hy' : y ∈ Submodule.span ℝ (Set.range (x ∘ s)) := by rw [sp']; exact hy
      have : Submodule.span ℝ (Set.range (x ∘ s)) ≤ LinearMap.ker Δ := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨r, rfl⟩
        show Δ ((x ∘ s) r) = 0
        simp only [Δ, firstRow_apply]
        refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero r).symm ?_
        funext k
        simp [Matrix.of_apply]
      exact this hy'
    have Δj : Δ (x j) ≠ 0 := by
      have h1 : LinearIndependent ℝ (Fin.cons (x j) (x ∘ s) : Fin (n + 1) → Fin (n + 1) → ℝ) := by
        refine linearIndependent_finCons.2 ⟨li', ?_⟩
        rw [sp']
        exact fun h => e3.ne' h
      have h2 := (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (Fin.cons (x j) (x ∘ s) : Fin (n + 1) → Fin (n + 1) → ℝ))).1 h1
      rw [Matrix.isUnit_iff_isUnit_det] at h2
      simp only [Δ, firstRow_apply]
      exact h2.ne_zero
    have prop : ∀ y, Δ y = H1 y / H1 (x j) * Δ (x j) := by
      intro y
      have h1 := zero (y - (H1 y / H1 (x j)) • x j) (by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ e3.ne', sub_self])
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
      exact h1
    have sgnK : ∀ i, SignType.sign (Δ' (x' j) * Δ' (x' i)) = SignType.sign (H1 (x i)) := by
      intro i
      rw [sign_mul, ← sgn, ← sgn, ← sign_mul, prop (x i)]
      have : Δ (x j) * (H1 (x i) / H1 (x j) * Δ (x j)) = (Δ (x j) ^ 2 / H1 (x j)) * H1 (x i) := by ring
      rw [this, sign_mul, sign_pos (by positivity), one_mul]
    refine ⟨Δ' (x' j) • Δ', fun _ => ⟨fun i => ?_, fun i hi => ?_, ?_⟩⟩
    · show 0 ≤ Δ' (x' j) * Δ' (x' i)
      rw [← sign_nonneg_iff, sgnK, sign_nonneg_iff]; exact e1 i
    · show Δ' (x' j) * Δ' (x' i) = 0
      rw [← sign_eq_zero_iff, sgnK, sign_eq_zero_iff]; exact e2 i hi
    · show 0 < Δ' (x' j) * Δ' (x' j)
      rw [← sign_eq_one_iff, sgnK, sign_eq_one_iff]; exact e3
  choose K hK using step
  let J : Finset I := Finset.univ.filter fun j => 0 < H (x j)
  have hJ : ∀ j ∈ J, 0 < H (x j) := fun j hj => (Finset.mem_filter.1 hj).2
  refine ⟨∑ j ∈ J, K j, fun i => ?_⟩
  have h1 : (∑ j ∈ J, K j) (x' i) = ∑ j ∈ J, K j (x' i) := LinearMap.sum_apply _ _ _
  rw [h1]
  have h2 : ∀ j ∈ J, 0 ≤ K j (x' i) := fun j hj => (hK j (hJ j hj)).1 i
  refine ⟨Finset.sum_nonneg h2, fun h3 => ?_, fun h3 => Finset.sum_eq_zero fun j hj => (hK j (hJ j hj)).2.1 i h3⟩
  by_contra h4
  have h5 : 0 < H (x i) := lt_of_le_of_ne (h0 i) (Ne.symm h4)
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h3 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h5⟩)
  exact (hK i h5).2.2.ne' h6

end forms

variable {N d : ℕ}

/-- the vector `(1, p)` -/
def lift (p : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cons 1 p

theorem dual_lift (H : Dual ℝ (Fin (d + 1) → ℝ)) (p : Fin d → ℝ) :
    H (lift p) = H (Pi.single 0 1) + ∑ k, H (Pi.single (Fin.succ k) 1) * p k := by
  have h1 : lift p = ∑ i, (lift p i) • (Pi.single i 1 : Fin (d + 1) → ℝ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1]
  rw [map_sum, Fin.sum_univ_succ]
  simp only [map_smul, smul_eq_mul, lift, Fin.cons_zero, Fin.cons_succ, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem span_lift (v : Fin N → Fin d → ℝ) (h : affineSpan ℝ (Set.range v) = ⊤) : Submodule.span ℝ (Set.range fun i => lift (v i)) = ⊤ := by
  by_contra hne
  obtain ⟨u, hu⟩ : ∃ u, u ∉ Submodule.span ℝ (Set.range fun i => lift (v i)) := by
    by_contra hc
    push Not at hc
    exact hne (Submodule.eq_top_iff'.2 hc)
  obtain ⟨H, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hu
  -- the form is 0 at each vertex, so it is 0 at each point
  let g : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun p => H (lift p)
      linear := H.comp (LinearMap.pi (Fin.cons 0 fun k => LinearMap.proj k))
      map_vadd' := fun p w => by
        rw [vadd_eq_add, vadd_eq_add, LinearMap.comp_apply, ← map_add]
        congr 1
        funext k
        refine Fin.cases ?_ (fun k => ?_) k
        · simp [lift]
        · simp [lift] }
  have h3 : ∀ p, g p = 0 := by
    intro p
    have h4 : affineSpan ℝ (Set.range v) ≤ (AffineSubspace.mk' (0 : ℝ) (⊥ : Submodule ℝ ℝ)).comap g := by
      refine affineSpan_le.2 ?_
      rintro _ ⟨i, rfl⟩
      have : g (v i) = 0 := LinearMap.mem_ker.1 (h2 (Submodule.subset_span ⟨i, rfl⟩))
      show g (v i) ∈ AffineSubspace.mk' (0 : ℝ) (⊥ : Submodule ℝ ℝ)
      rw [this]; exact AffineSubspace.self_mem_mk' _ _
    rw [h] at h4
    have h5 : g p ∈ AffineSubspace.mk' (0 : ℝ) (⊥ : Submodule ℝ ℝ) := h4 (AffineSubspace.mem_top ℝ _ p)
    rw [AffineSubspace.mem_mk'] at h5
    simpa using h5
  have h4 : ∀ p : Fin d → ℝ, H (Pi.single 0 1) + ∑ k, H (Pi.single (Fin.succ k) 1) * p k = 0 := fun p => (dual_lift H p).symm.trans (h3 p)
  have h5 : H (Pi.single 0 1) = 0 := by simpa using h4 0
  have h6 : ∀ k, H (Pi.single (Fin.succ k) 1) = 0 := fun k => by
    have := h4 (Pi.single k 1)
    rw [h5, zero_add, Finset.sum_eq_single k] at this
    · simpa using this
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine h1 ?_
  have h7 : u = ∑ i, u i • (Pi.single i 1 : Fin (d + 1) → ℝ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h7, map_sum, Fin.sum_univ_succ, map_smul, h5]
  simp [h6]

/-- **The signs of the determinants fix the faces.** Let the points `v i` span the space affinely, and let the determinants of the vectors `(1, v i)` and those of the
vectors `(1, w i)` have the same signs. Then each face of `v` is a face of `w`. -/
theorem face_of_signs (v w : Fin N → Fin d → ℝ) (hv : affineSpan ℝ (Set.range v) = ⊤)
    (h : ∀ s : Fin (d + 1) → Fin N, SignType.sign (Matrix.det (Matrix.of fun r => lift (v (s r)))) = SignType.sign (Matrix.det (Matrix.of fun r => lift (w (s r)))))
    (Z : Set (Fin N)) (hZ : PU6.IsFace v Z) : PU6.IsFace w Z := by
  obtain ⟨b, a, h1, rfl⟩ := hZ
  let H : Dual ℝ (Fin (d + 1) → ℝ) := ∑ k, (Fin.cons b a : Fin (d + 1) → ℝ) k • LinearMap.proj k
  have hH : ∀ p, H (lift p) = b + ∑ k, a k * p k := by
    intro p
    simp only [H, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [Fin.sum_univ_succ]
    simp [lift]
  obtain ⟨H', h2⟩ := transfer (fun i => lift (v i)) (fun i => lift (w i)) (span_lift v hv) h H fun i => by rw [hH]; exact h1 i
  refine ⟨H' (Pi.single 0 1), fun k => H' (Pi.single (Fin.succ k) 1), fun i => ?_, Set.ext fun i => ?_⟩
  · rw [← dual_lift]; exact (h2 i).1
  · show b + ∑ k, a k * v i k = 0 ↔ H' (Pi.single 0 1) + ∑ k, H' (Pi.single (Fin.succ k) 1) * w i k = 0
    rw [← dual_lift, ← hH]; exact (h2 i).2.symm

end SignPatterns
