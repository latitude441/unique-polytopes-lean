/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Rational.Coordinates

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Rational.FormsRecovered

Recovering the forms, third file: from the realization in `V` to the numbers, and back.

CREDIT. The integer grid, the quadratic functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler,
*Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3.
There the points of the grid are the vertices. Here, as in Section 14 of the paper, the functions are the vertices and the points of the grid are linear forms.
-/

open Module

namespace RatPU

/-- five vectors without a relation in a 5-dimensional space give coordinates -/
theorem iso5 {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (hV : finrank ℝ V = 5) (w0 w1 w2 w3 w4 : V)
    (hi : ∀ c0 c1 c2 c3 c4 : ℝ, c0 • w0 + c1 • w1 + c2 • w2 + c3 • w3 + c4 • w4 = 0 → c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) :
    ∃ g : (Fin 5 → ℝ) ≃ₗ[ℝ] V, ∀ y, g y = y 0 • w0 + y 1 • w1 + y 2 • w2 + y 3 • w3 + y 4 • w4 := by
  let T : (Fin 5 → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ ![w0, w1, w2, w3, w4]
  have hT : ∀ y, T y = y 0 • w0 + y 1 • w1 + y 2 • w2 + y 3 • w3 + y 4 • w4 := fun y => by
    simp [T, Fintype.linearCombination_apply, Fin.sum_univ_five]
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun y hy => by
    rw [hT] at hy
    obtain ⟨h0, h1, h2, h3, h4⟩ := hi _ _ _ _ _ hy
    funext i
    fin_cases i
    exacts [h0, h1, h2, h3, h4]
  exact ⟨LinearMap.linearEquivOfInjective T inj (by simp [hV]), fun y => by
    rw [LinearMap.linearEquivOfInjective_apply]; exact hT y⟩

theorem indep2 {M a1 a2 b1 b2 x y : ℝ} (hb : b1 = b2) (sa : 0 < a2 - a1) (sb : 0 < b1 + M * b2)
    (h1 : x * a1 + y * a2 = 0) (h2 : x * b1 + y * b2 = 0) : x = 0 ∧ y = 0 := by
  subst hb
  have hb : b1 ≠ 0 := by rintro rfl; simp at sb
  have e : x + y = 0 := (mul_eq_zero.1 (show (x + y) * b1 = 0 by linarith)).resolve_right hb
  have : x * (a2 - a1) = 0 := by linear_combination a2 * e - h1
  have hx := (mul_eq_zero.1 this).resolve_right sa.ne'
  exact ⟨hx, by linarith⟩

/-- The basic functions alone fix the forms (the first half of the uniqueness in Theorem 14.3), for `m+1` columns and `n+1` rows (indices `0..m` and `0..n`), a site set `S`
and a centre set `O` with `Adm m n O S`: `11 ≤ m` and `11 ≤ n` (`hm, hn`); `S` lies in the grid (`box`) and meets every column and every row
(`col, row`); each centre lies in `[3, 2m-3] × [3, 2n-3]` (`cen`), each first coordinate `a` and each second coordinate `b` of that range occurs
(`cenA, cenB`); for each centre the two groups of three rectangle corners lie in `S` (`rect1, rect2`); the sites `req m n` lie in `S` (`sp`);
the forms of the centres and of `spec m n` are nonnegative on `S` (`nnO, nnS`).

Source: Sections 2 and 3 of the preprint of A. S. Ziegler, for `m + 1` columns, `n + 1` rows and a set `O` of centres in place of one centre for each `a`.

Hand proof. Let `r` be the given form of the height. The forms of `H_m, H_-1, K_n, K_-1` are diagonal with positive diagonal on the four ray
vectors `u-, u+, v-, v+`, and `r` is zero on them and positive on a site vector `o`. So `o, u-, u+, v-, v+` is a basis of `V`, and each site
vector is a positive multiple of `o + a u- + b u+ + c v- + d v+`.
(1) `a, b` depend on the column only. If two sites of column `x` differ, `H_(x-1)` and `H_x` have proportional parts on `(u-, u+)`. For `x = 0`
this is impossible because `H_-1` is zero on `u-` alone. For `x > 0` it makes `H_x` a multiple of `H_(x-1)`, against a site of column `x-1`.
Likewise `c, d` depend on the row only. Let `A_x` be the point `(a, b)` of column `x` and `e_i = A_(i+1) - A_i`; `e_i, e_(i+1)` are independent
by the signs of `H_i, H_(i+1)`.
(2) An ordinary form with centre `(a, b)` is a function of the column plus a function of the row. Three corners of a rectangle give two equal
values of each. All `a` in `3..2m-3` occur, so `e_(i+1)` is parallel to `A_(i+3) - A_i`, and `A_(i+3) - A_(i+1)` to `A_(i+4) - A_i`. The first
gives `e_i + e_(i+2) = l_i e_(i+1)`, the second gives `l_i = l_(i+1)`. So `l` is one constant, and `H_0` at columns 2 and 3 gives `l > -1`. The
same holds for rows; it uses only that all `b` in `3..2n-3` occur.
(3) `X1, X2` are zero on `v-` and positive on `v+`. Let `D_z` be the coordinate `d` of row `z`, `h = D_5 - D_4`, `k = D_5 - D_0`. The contacts of
`X1` give `k = (1 + l) h` and `h` is not 0; those of `X2` give `k - h = (l^2 - 2) h`. So `(l - 2)(l + 1) = 0` and `l = 2`. Rows: `Y1, Y2`.
(4) So all four coordinates are quadratic polynomials in the index. The contacts of `X1`, `Y1` and `Z` then say that the linear map `g` that
takes `(1, x, x^2, z, z^2)` to the site vector takes `U-, U+, V-, V+` to multiples of `u-, u+, v-, v+`; the signs of `H_0, K_0` make the factors
positive. These four relations also give that `g` is injective.

Fidelity. `V` is any real space of dimension 5, `x'` the homogeneous vectors of the labelled vertices and `f'` the supporting forms, with zeros
and signs exactly those of the model. The conclusion is a linear isomorphism that respects the labels up to positive factors, that is, a
projective map of the polytopes. `m` and `n` may differ, and `O` is any finite set of centres with the conditions of
`Adm` (`cen, cenA, cenB, rect1, rect2, nnO`). -/
theorem partA_proved (m n : ℤ) (O : Finset (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (h : Adm m n O S) : Rigid (pts m n S) (sel m n O) := by
  classical
  intro V _ _ _ hV x' f' H
  have hm := h.hm
  have hn := h.hn
  let X : Z5 → V := fun y => if hy : y ∈ pts m n S then x' ⟨y, hy⟩ else 0
  let φ : Z5 → Dual ℝ V := fun f => if hf : f ∈ sel m n O then f' ⟨f, hf⟩ else 0
  have hX : ∀ y : pts m n S, x' y = X y.1 := fun y => by simp [X, y.2]
  have HT : ∀ f ∈ sel m n O, ∀ y ∈ pts m n S, 0 ≤ φ f (X y) ∧ (φ f (X y) = 0 ↔ f ⬝ᵥ y = 0) := fun f hf y hy => by
    have := H ⟨f, hf⟩ ⟨y, hy⟩
    simpa [X, φ, hf, hy] using this
  have mS : ∀ s ∈ S, site s ∈ pts m n S := fun s hs => Or.inl ⟨s, hs, rfl⟩
  have mUm : Um ∈ pts m n S := Or.inr (by simp)
  have mUp : Up m ∈ pts m n S := Or.inr (by simp)
  have mVm : Vm ∈ pts m n S := Or.inr (by simp)
  have mVp : Vp n ∈ pts m n S := Or.inr (by simp)
  obtain ⟨z0, hs0⟩ := h.col 0 le_rfl (by omega)
  have mht : ht ∈ sel m n O := Or.inl (Or.inl (Or.inl (Or.inl rfl)))
  have ht_s : ∀ s, ht ⬝ᵥ site s = 1 := fun s => by simp [dotProduct, Fin.sum_univ_five, ht, site]
  have r1 : φ ht (X Um) = 0 := (HT _ mht _ mUm).2.2 (by simp [dotProduct, Fin.sum_univ_five, ht, Um])
  have r2 : φ ht (X (Up m)) = 0 := (HT _ mht _ mUp).2.2 (by simp [dotProduct, Fin.sum_univ_five, ht, Up])
  have r3 : φ ht (X Vm) = 0 := (HT _ mht _ mVm).2.2 (by simp [dotProduct, Fin.sum_univ_five, ht, Vm])
  have r4 : φ ht (X (Vp n)) = 0 := (HT _ mht _ mVp).2.2 (by simp [dotProduct, Fin.sum_univ_five, ht, Vp])
  have rs : ∀ s ∈ S, 0 < φ ht (X (site s)) := fun s hs => pos_of (HT _ mht _ (mS s hs)) (by rw [ht_s]; norm_num)
  have indep : ∀ c0 c1 c2 c3 c4 : ℝ, c0 • X (site (0, z0)) + c1 • X Um + c2 • X (Up m) + c3 • X Vm + c4 • X (Vp n) = 0 →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 := by
    intro c0 c1 c2 c3 c4 e
    have ap : ∀ f, c0 * φ f (X (site (0, z0))) + c1 * φ f (X Um) + c2 * φ f (X (Up m)) + c3 * φ f (X Vm) + c4 * φ f (X (Vp n)) = 0 := by
      intro f
      have := congrArg (φ f) e
      simpa only [map_add, map_smul, map_zero, smul_eq_mul] using this
    have t0 : c0 = 0 := by
      have := ap ht
      rw [r1, r2, r3, r4] at this
      exact (mul_eq_zero.1 (by linarith)).resolve_right (rs _ hs0).ne'
    subst t0
    have a1 : Hf m ∈ sel m n O := Hf_mem (by omega) le_rfl
    have a2 : Hf (-1) ∈ sel m n O := Hf_mem le_rfl (by omega)
    have a3 : Kf n ∈ sel m n O := Kf_mem (by omega) le_rfl
    have a4 : Kf (-1) ∈ sel m n O := Kf_mem le_rfl (by omega)
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · have := ap (Hf m)
      rw [(HT _ a1 _ mUp).2.2 (by rw [Hf_Up]; ring), (HT _ a1 _ mVm).2.2 (Hf_Vm m), (HT _ a1 _ mVp).2.2 (Hf_Vp n m)] at this
      exact (mul_eq_zero.1 (by linarith)).resolve_right (pos_of (HT _ a1 _ mUm) (by rw [Hf_Um]; omega)).ne'
    · have := ap (Hf (-1))
      rw [(HT _ a2 _ mUm).2.2 (by rw [Hf_Um]; ring), (HT _ a2 _ mVm).2.2 (Hf_Vm _), (HT _ a2 _ mVp).2.2 (Hf_Vp n _)] at this
      exact (mul_eq_zero.1 (by linarith)).resolve_right (pos_of (HT _ a2 _ mUp) (by rw [Hf_Up]; omega)).ne'
    · have := ap (Kf n)
      rw [(HT _ a3 _ mVp).2.2 (by rw [Kf_Vp]; ring), (HT _ a3 _ mUm).2.2 (Kf_Um n), (HT _ a3 _ mUp).2.2 (Kf_Up m n)] at this
      exact (mul_eq_zero.1 (by linarith)).resolve_right (pos_of (HT _ a3 _ mVm) (by rw [Kf_Vm]; omega)).ne'
    · have := ap (Kf (-1))
      rw [(HT _ a4 _ mVm).2.2 (by rw [Kf_Vm]; ring), (HT _ a4 _ mUm).2.2 (Kf_Um _), (HT _ a4 _ mUp).2.2 (Kf_Up m _)] at this
      exact (mul_eq_zero.1 (by linarith)).resolve_right (pos_of (HT _ a4 _ mVp) (by rw [Kf_Vp]; omega)).ne'
  obtain ⟨g0, hg0⟩ := iso5 hV _ _ _ _ _ indep
  let y : ℤ × ℤ → Fin 5 → ℝ := fun s => g0.symm (X (site s))
  have hy : ∀ s, X (site s) = y s 0 • X (site (0, z0)) + y s 1 • X Um + y s 2 • X (Up m) + y s 3 • X Vm + y s 4 • X (Vp n) := fun s => by
    rw [← hg0]; exact (g0.apply_symm_apply _).symm
  have ey : ∀ f s, φ f (X (site s)) = y s 0 * φ f (X (site (0, z0))) + y s 1 * φ f (X Um) + y s 2 * φ f (X (Up m)) + y s 3 * φ f (X Vm) +
      y s 4 * φ f (X (Vp n)) := fun f s => by
    have := congrArg (φ f) (hy s)
    simpa only [map_add, map_smul, smul_eq_mul] using this
  have y0 : ∀ s ∈ S, 0 < y s 0 := fun s hs => by
    have := rs s hs
    rw [ey, r1, r2, r3, r4] at this
    simp only [mul_zero, add_zero] at this
    exact (pos_iff_pos_of_mul_pos this).2 (rs _ hs0)
  obtain ⟨a0, a1, a2, b0, b1, b2, e0, e1, e2, d0, d1, d2, hs, ha, hb, sa, sb, he, hd, se, sd⟩ := core h (fun f => φ f (X (site (0, z0))))
    (fun f => φ f (X Um)) (fun f => φ f (X (Up m))) (fun f => φ f (X Vm)) (fun f => φ f (X (Vp n)))
    (fun s => y s 1 / y s 0) (fun s => y s 2 / y s 0) (fun s => y s 3 / y s 0) (fun s => y s 4 / y s 0)
    (fun f hf s hs => by
      have p := y0 s hs
      have E := HT f hf _ (mS s hs)
      have q : φ f (X (site s)) = y s 0 * (φ f (X (site (0, z0))) + y s 1 / y s 0 * φ f (X Um) + y s 2 / y s 0 * φ f (X (Up m)) +
          y s 3 / y s 0 * φ f (X Vm) + y s 4 / y s 0 * φ f (X (Vp n))) := by
        rw [ey]; field_simp
      rw [q, mul_eq_zero, or_iff_right p.ne'] at E
      exact ⟨nonneg_of_mul_nonneg_right E.1 p, E.2⟩)
    (fun f hf => HT f hf _ mUm) (fun f hf => HT f hf _ mUp) (fun f hf => HT f hf _ mVm) (fun f hf => HT f hf _ mVp)
  generalize X (site (0, z0)) = o at *
  generalize hu1 : X Um = u1 at *
  generalize hu2 : X (Up m) = u2 at *
  generalize hv1 : X Vm = v1 at *
  generalize hv2 : X (Vp n) = v2 at *
  obtain ⟨g, hg⟩ := iso5 hV (o + a0 • u1 + b0 • u2 + e0 • v1 + d0 • v2) (a1 • u1 + b1 • u2) (a2 • u1 + b2 • u2) (e1 • v1 + d1 • v2)
    (e2 • v1 + d2 • v2) (by
      intro c0 c1 c2 c3 c4 e
      obtain ⟨t0, t1, t2, t3, t4⟩ := indep c0 (c0 * a0 + c1 * a1 + c2 * a2) (c0 * b0 + c1 * b1 + c2 * b2) (c0 * e0 + c3 * e1 + c4 * e2)
        (c0 * d0 + c3 * d1 + c4 * d2) (by rw [← e]; module)
      subst t0
      simp only [zero_mul, zero_add] at t1 t2 t3 t4
      obtain ⟨i1, i2⟩ := indep2 hb sa sb t1 t2
      obtain ⟨i3, i4⟩ := indep2 hd se sd t3 t4
      exact ⟨rfl, i1, i2, i3, i4⟩)
  have fin : ∀ x ∈ pts m n S, ∃ k : ℝ, 0 < k ∧ X x = k • g (toR x) := by
    rintro x (⟨s, hsS, rfl⟩ | hx)
    · refine ⟨y s 0, y0 s hsS, ?_⟩
      obtain ⟨q1, q2, q3, q4⟩ := hs s hsS
      have p := (y0 s hsS).ne'
      rw [div_eq_iff p] at q1 q2 q3 q4
      rw [hy s, q1, q2, q3, q4, hg]
      simp only [toR, site, Matrix.cons_val, Int.cast_one, Int.cast_pow]
      module
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · refine ⟨(a2 - a1)⁻¹, inv_pos.2 sa, ?_⟩
        have : g (toR Um) = (a2 - a1) • u1 := by
          rw [hg, hb]; simp only [toR, Um, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg]; module
        rw [this, inv_smul_smul₀ sa.ne', hu1]
      · refine ⟨(b1 + (2 * m + 1) * b2)⁻¹, inv_pos.2 sb, ?_⟩
        have : g (toR (Up m)) = (b1 + (2 * m + 1) * b2) • u2 := by
          rw [hg, show a1 = -((2 * m + 1) * a2) by linarith]
          simp only [toR, Up, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_ofNat]; module
        rw [this, inv_smul_smul₀ sb.ne', hu2]
      · refine ⟨(e2 - e1)⁻¹, inv_pos.2 se, ?_⟩
        have : g (toR Vm) = (e2 - e1) • v1 := by
          rw [hg, hd]; simp only [toR, Vm, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg]; module
        rw [this, inv_smul_smul₀ se.ne', hv1]
      · refine ⟨(d1 + (2 * n + 1) * d2)⁻¹, inv_pos.2 sd, ?_⟩
        have : g (toR (Vp n)) = (d1 + (2 * n + 1) * d2) • v2 := by
          rw [hg, show e1 = -((2 * n + 1) * e2) by linarith]
          simp only [toR, Vp, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_ofNat]; module
        rw [this, inv_smul_smul₀ sd.ne', hv2]
  choose k hk using fun x : pts m n S => fin x.1 x.2
  exact ⟨g, k, fun x => ⟨(hk x).1, (hX x).trans (hk x).2⟩⟩

/-- the statement with all arguments written out -/
example : ∀ (m n : ℤ) (O : Finset (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (_ : Adm m n O S), Rigid (pts m n S) (sel m n O) := partA_proved

end RatPU
