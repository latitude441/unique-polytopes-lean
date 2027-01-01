/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.Model
public import Library.NumberFields.Down

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. It is the part "a realization over L gives Y in L" of the printed Theorem 10.2 (Projectively unique polytopes in every dimension at least four: their number and their fields of realization), for projective images, and it does not use the rigidity condition of the system.

Objects. N1, M1 are natural numbers, X is a finite set of real numbers in (0, N1) that are not integers, and C is a family of caps, that is, of functions la (x - c)^2 + mu (z - d)^2 - rho with la, mu, rho > 0. The conditions Sys0 are: each cap is positive for x >= N1 or z >= M1; each cap is negative at some cell; where one cap is negative at a cell, every other one is positive; each cap is determined by its zeros at the cells, up to a factor. (A cell is a pair of a column in X or 0, ..., N1 and an integer row 0, ..., M1. The condition that the caps fix the points over X is not assumed.) The columns x_0 < x_1 < ... are the numbers of X and the integers 0, ..., N1 + 100, nn = N1 + |X| + 101 in number. T(x,z)(e) = e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2 on R^5. The polytope pol in R^4 has a vertex for each side of the column polygon (for c + 1 < nn the vector of the function (x - x_c)(x - x_(c+1))), for each side of the row polygon (the function (z - r)(z - r - 1)) and for each cap; the vertex is the vector vec(v) of R^5, divided by its value under a positive linear form and written in four coordinates.

cov0. A linear form phi on R^5 that is 0 at the sides t-1, t of the columns (1 <= t, t + 1 < nn) and at the sides 0, 1 of the rows is phi_0 T(x_t, 1). The first two equations have the difference (x_(t+1) - x_(t-1))(x_t phi_0 - phi_1) = 0, so phi_1 = x_t phi_0 and phi_2 = x_t^2 phi_0; the other two are phi_4 = phi_3 and 2 phi_0 - 3 phi_3 + phi_4 = 0, so phi_3 = phi_4 = phi_0.

ratio0. Let w be a family of points of R^4 with coordinates in the subfield L, B a linear bijection from R x R^4 to R^5 with B(1, w_v) = m_v vec(v), m_v not 0, T0 = T(x_t, 1), and v0 a vertex with T0(vec(v0)) not 0. Put psi = T0 composed with B and s = psi(1, w_(v0)). Let pi be an L-linear projection from R onto L (proj_L), and let psi' be the form with the coefficients of psi/s after the map pi. Since w_v has coordinates in L, psi'(1, w_v) = pi(psi(1, w_v)/s). So psi' is 0 at (1, w_v) whenever T0(vec(v)) = 0. By cov0, psi' is a multiple of psi, and the comparison at v0, where pi(1) = 1, shows psi' = psi/s at all (1, w_v). So m_v T0(vec(v))/s is in L for all v.

down0. Let w be a projective image of pol with all coordinates in L, and x in X. The projective map and the linear bijection between R^5 and R x R^4 that belongs to pol give B and factors m_v, not 0. The number x is a column x_t with 1 <= t and t + 1 < nn, because 0 and N1 + 1 are columns and 0 < x < N1. The integers N1, ..., N1 + 100 are the last 101 columns, in order. Apply ratio0 to the column x, with a factor s, and to the column N1 + 1, with a factor s'. At the side between c = N1 + q and c + 1, for 10 <= q <= 99, the numbers m_v (x - c)(x - c - 1)/s and m_v (N1 + 1 - c)(N1 - c)/s' are in L. The integer (N1 + 1 - c)(N1 - c) is not 0. So with rho = s'/s, which is not 0, the numbers r_q = rho (x - N1 - q)(x - N1 - q - 1) are in L. Then r_10 - 2 r_11 + r_12 = 2 rho gives that rho is in L, and r_10 - r_11 = 2 rho (x - N1 - 11) gives that x is in L.

The other results of the file.
The field half of the engine. If a projective image (with names) of the polytope of a WEAK system (PT4.Cls.Sys0: conditions
(I1) to (I3), no rigidity) has all its coordinates in a subfield L of R, then all further columns X are in L.
Let w be the image, homogenized: a linear bijection B carries (1, w v) to m(v) times the vector of the vertex v. For a column x_t and the row 1 the form T(x_t, 1) is, up to a factor, the only linear form that is 0 at the two sides of A at x_t and at the two sides of B at the row 1 (cov). Its coefficients in the coordinates of w solve linear equations over L; an L-linear projection R -> L that fixes L gives a second solution, so the same form up to a factor: m(v) T(x_t,1)(v) / s(x_t) is in L for all v (ratio). Compare the cell of the column of x with the cell of the integer column N1+1 at the sides of A between the integer columns N1+q, N1+q+1 (q = 10, 11, 12): rho (x - c)(x - c - 1) is in L for c = N1+q, with one number rho /= 0; second differences give rho in L, first differences give x in L.

Hand proof: a linear bijection B carries (1, w v) to m(v) times the vector of the vertex v. For a column x_t and the row 1 the form T(x_t, 1) is, up to a factor, the only linear form that is 0 at the two sides of A at x_t and the two sides of B at the row 1 (cov0). Its coefficients in the coordinates of w solve linear equations over L; an L-linear projection R -> L that fixes L gives a second solution, hence the same form up to a factor: m(v) T(x_t,1)(v) / s(x_t) is in L for all v (ratio0). Compare the cell of the column x with the cells of the integer columns N1+q, N1+q+1 (q = 10, 11, 12): rho (x - c)(x - c - 1) is in L for c = N1 + q, with one number rho /= 0; second differences give rho in L, first differences give x in L (down0). down_c is down0 on the common vertex set VV.

Notes on the statements. PU6.IsProjIso is the definition. `down0`: for every weak system, every subfield L of R and every projective image w with names of `pol`, if all coordinates of w are in L then every x in X is in L. `down_c` is the same for the polytope `Qc` (the same points on the common vertex set).

=== STATEMENTS
* down0 : Let N1, M1 be natural numbers, X a finite set of real numbers and C a family of caps (over any index set) with the conditions Sys0: each x in X satisfies 0 < x < N1 and is not an integer; each cap has la, mu, rho > 0; each cap is positive at all real (x,z) with x >= N1 or z >= M1; each cap is negative at some cell; where a cap is negative at a cell, each other cap is positive; each function e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2 that is 0 at all cells where a cap is 0 is a multiple of this cap. Let w be a family of points of R^4 and sigma a bijection from the vertices of the polytope pol of the system to the index set of w such that a projective map (a linear bijection g of R x R^4 with g(1, pol_v) = k_v (1, w_(sigma v)), k_v > 0) carries pol to w. If L is a subfield of R that contains all coordinates of all points of w, then every x in X is in L.
  Reader verdict: FAITHFUL
* cov0, ratio0, down_c : Words. The capped free sum of two polygons: the columns are the sides of a convex polygon whose vertices are the points (x, x^2) for the numbers x of a finite list; the rows are the sides of a second polygon, over integers; a cap is one more point, given by an elliptic function F(x,z) = la x^2 + mu z^2 + (linear terms); a cell (x, z) is a hole of the cap if F(x,z) < 0 and a rim cell if F(x,z) = 0; a valid cell is no hole of any cap. A weak system is such data with the conditions that make the sum a polytope; nothing is asked on rigidity.
-/

/-! # Universal: down

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith

namespace PT4.Eng

section

variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}

/-- the form of a cell is known from its four sides, up to a factor -/
theorem cov0 (hg : PT4.Arith.Good N1 X) {t : ℕ} (h1 : 1 ≤ t) (h2 : t + 1 < nn N1 X) (φ : Dual ℝ (Fin 5 → ℝ))
    (a1 : φ (vec N1 M1 X C (.inl ((t - 1 : ℕ) : ZMod (nn N1 X)))) = 0) (a2 : φ (vec N1 M1 X C (.inl (t : ZMod (nn N1 X)))) = 0)
    (b1 : φ (vec N1 M1 X C (.inr (.inl ((0 : ℕ) : ZMod (mm M1))))) = 0) (b2 : φ (vec N1 M1 X C (.inr (.inl ((1 : ℕ) : ZMod (mm M1))))) = 0) :
    φ = φ (Pi.single 0 1) • TL (pt (col N1 X t)) (pt (1 : ℝ)) := by
  have m1 := col_mono hg (by omega : t - 1 < t) (by omega)
  have m2 := col_mono hg (by omega : t < t + 1) h2
  have t1 : t - 1 + 1 < nn N1 X := by omega
  have r0 : 0 + 1 < mm M1 := by simp only [mm]; omega
  have r1 : 1 + 1 < mm M1 := by simp only [mm]; omega
  rw [dual5] at a1 a2 b1 b2
  simp only [vec, vt (by omega : t < nn N1 X), vt (by omega : t - 1 < nn N1 X), side, h2, t1, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at a1 a2
  simp only [vec, vr (by omega : 0 < mm M1), vr (by omega : 1 < mm M1), side, r0, r1, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at b1 b2
  rw [Nat.sub_add_cancel h1] at a1
  push_cast at b1 b2
  have c1 : φ (Pi.single 1 1) = col N1 X t * φ (Pi.single 0 1) := by
    have : (col N1 X (t + 1) - col N1 X (t - 1)) * (col N1 X t * φ (Pi.single 0 1) - φ (Pi.single 1 1)) = 0 := by linear_combination a2 - a1
    have := (mul_eq_zero.1 this).resolve_left (by linarith)
    linarith
  have c2 : φ (Pi.single 2 1) = col N1 X t ^ 2 * φ (Pi.single 0 1) := by rw [c1] at a2; linear_combination a2
  have c3 : φ (Pi.single 3 1) = φ (Pi.single 0 1) := by linarith
  have c4 : φ (Pi.single 4 1) = φ (Pi.single 0 1) := by linarith
  refine LinearMap.ext fun e => ?_
  rw [dual5 φ e, LinearMap.smul_apply, TL_apply, smul_eq_mul, c1, c2, c3, c4]
  simp only [PT4.Red.T, pt]; ring

/-- the values of the form of the cell (x_t, 1) at the vertices of a realization over L are in L, up to one factor -/
theorem ratio0 (hg : PT4.Arith.Good N1 X) (L : Subfield ℝ) {w : Vtx ι N1 M1 X → Fin 4 → ℝ} (hw : ∀ v j, w v j ∈ L) (B : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ))
    {m : Vtx ι N1 M1 X → ℝ} (hm : ∀ v, m v ≠ 0 ∧ B (1, w v) = m v • vec N1 M1 X C v) {t : ℕ} (h1 : 1 ≤ t) (h2 : t + 1 < nn N1 X)
    (v0 : Vtx ι N1 M1 X) (h0 : TL (pt (col N1 X t)) (pt (1 : ℝ)) (vec N1 M1 X C v0) ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ v, m v * TL (pt (col N1 X t)) (pt (1 : ℝ)) (vec N1 M1 X C v) / s ∈ L := by
  obtain ⟨π, p1, p2, p3, p4⟩ := proj_L L
  let T0 := TL (pt (col N1 X t)) (pt (1 : ℝ))
  let ψ : Dual ℝ (ℝ × (Fin 4 → ℝ)) := T0 ∘ₗ B.toLinearMap
  have hψ : ∀ v, ψ (1, w v) = m v * T0 (vec N1 M1 X C v) := by
    intro v
    show T0 (B (1, w v)) = _
    rw [(hm v).2, map_smul, smul_eq_mul]
  have s0 : ψ (1, w v0) ≠ 0 := by rw [hψ]; exact mul_ne_zero (hm v0).1 h0
  refine ⟨ψ (1, w v0), s0, ?_⟩
  -- the projected form
  let q : ℝ → ℝ := fun x => π (x / ψ (1, w v0))
  have q0 : q 0 = 0 := by simp only [q, zero_div]; exact p2 0 L.zero_mem
  let ψ' : Dual ℝ (ℝ × (Fin 4 → ℝ)) :=
    { toFun := fun y => q (ψ (1, 0)) * y.1 + ∑ k, q (ψ (0, Pi.single k 1)) * y.2 k
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := by
        intro c x
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun k _ => by ring }
  have psum : ∀ (s : Finset (Fin 4)) (f : Fin 4 → ℝ), π (∑ k ∈ s, f k) = ∑ k ∈ s, π (f k) := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty => simpa using p2 0 L.zero_mem
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, p3, ih]
  have hψ' : ∀ v, ψ' (1, w v) = q (ψ (1, w v)) := by
    intro v
    show q (ψ (1, 0)) * 1 + ∑ k, q (ψ (0, Pi.single k 1)) * w v k = _
    rw [form_at ψ (w v)]
    simp only [q]
    rw [add_div, p3, Finset.sum_div, psum, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← p4 _ (hw v k)]; congr 1; ring
  -- it is a multiple of ψ
  have hv : ∀ v, vec N1 M1 X C v = (m v)⁻¹ • B (1, w v) := by
    intro v; rw [(hm v).2, smul_smul, inv_mul_cancel₀ (hm v).1, one_smul]
  have van : ∀ v, T0 (vec N1 M1 X C v) = 0 → (ψ' ∘ₗ B.symm.toLinearMap) (vec N1 M1 X C v) = 0 := by
    intro v h
    show ψ' (B.symm (vec N1 M1 X C v)) = 0
    rw [hv v, map_smul, map_smul, LinearEquiv.symm_apply_apply, hψ', hψ, h, mul_zero, q0, smul_zero]
  have r0 : 0 + 1 < mm M1 := by simp only [mm]; omega
  have r1 : 1 + 1 < mm M1 := by simp only [mm]; omega
  have K := cov0 hg h1 h2 (ψ' ∘ₗ B.symm.toLinearMap)
    (van _ (by show TL _ _ _ = 0; rw [T_side (by omega), Nat.sub_add_cancel h1]; ring)) (van _ (by show TL _ _ _ = 0; rw [T_side h2]; ring))
    (van _ (by show TL _ _ _ = 0; rw [T_side' r0]; push_cast; ring)) (van _ (by show TL _ _ _ = 0; rw [T_side' r1]; push_cast; ring))
  obtain ⟨k, hk⟩ : ∃ k, k = (ψ' ∘ₗ B.symm.toLinearMap) (Pi.single 0 1) := ⟨_, rfl⟩
  rw [← hk] at K
  have K2 : ∀ v, ψ' (1, w v) = k * ψ (1, w v) := by
    intro v
    have := LinearMap.congr_fun K (B (1, w v))
    have e : (ψ' ∘ₗ B.symm.toLinearMap) (B (1, w v)) = ψ' (1, w v) := by
      show ψ' (B.symm (B (1, w v))) = _
      rw [LinearEquiv.symm_apply_apply]
    rw [e] at this
    exact this
  have k1 : 1 = k * ψ (1, w v0) := by
    rw [← K2, hψ']
    simp only [q]; rw [div_self s0]; exact (p2 1 L.one_mem).symm
  intro v
  have e : m v * T0 (vec N1 M1 X C v) / ψ (1, w v0) = ψ' (1, w v) := by
    rw [K2, ← hψ v, div_eq_iff s0]; linear_combination (ψ (1, w v)) * k1
  show m v * T0 (vec N1 M1 X C v) / ψ (1, w v0) ∈ L
  rw [e, hψ']
  exact p1 _

/-- a projective image over L gives X in L -/
theorem down0 (hA : PT4.Cls.Sys0 N1 M1 X C) {κ : Type} {w : κ → Fin 4 → ℝ} {σ : Vtx ι N1 M1 X ≃ κ} (h : PU6.IsProjIso (pol N1 M1 X C) w σ)
    (L : Subfield ℝ) (hw : ∀ i j, w i j ∈ L) : ∀ x ∈ X, x ∈ L := by
  intro x hx
  have hg : PT4.Arith.Good N1 X := hA.hX
  obtain ⟨g, k, hk⟩ := h
  -- the linear bijection
  let B := g.symm.trans (PT4.Cls.tht hA)
  have hB : ∀ v, (k v)⁻¹ * (hgt N1 M1 X C (vec N1 M1 X C v))⁻¹ ≠ 0 ∧ B (1, w (σ v)) = ((k v)⁻¹ * (hgt N1 M1 X C (vec N1 M1 X C v))⁻¹) • vec N1 M1 X C v := by
    intro v
    have hp := (PT4.Cls.vec_pos hA v).ne'
    have hq := (hk v).1.ne'
    refine ⟨mul_ne_zero (inv_ne_zero hq) (inv_ne_zero hp), ?_⟩
    have e1 : ((1, w (σ v)) : ℝ × (Fin 4 → ℝ)) = (k v)⁻¹ • g (1, pol N1 M1 X C v) := by
      rw [(hk v).2, smul_smul, inv_mul_cancel₀ hq, one_smul]
    show PT4.Cls.tht hA (g.symm (1, w (σ v))) = _
    rw [e1, map_smul, LinearEquiv.symm_apply_apply, map_smul]
    have e2 : (hgt N1 M1 X C (vec N1 M1 X C v))⁻¹ • vec N1 M1 X C v = PT4.Cls.tht hA (1, pol N1 M1 X C v) := by
      rw [inv_smul_eq_iff₀ hp]; exact PT4.Cls.tht_pol hA v
    rw [mul_smul, e2]
  obtain ⟨m, hm⟩ : ∃ m : Vtx ι N1 M1 X → ℝ, m = fun v => (k v)⁻¹ * (hgt N1 M1 X C (vec N1 M1 X C v))⁻¹ := ⟨_, rfl⟩
  have hB' : ∀ v, m v ≠ 0 ∧ B (1, w (σ v)) = m v • vec N1 M1 X C v := by rw [hm]; exact hB
  -- big columns
  have big : ∀ q ≤ 100, col N1 X (N1 + X.card + q) = N1 + q := fun q hq => col_big hg q hq
  have lt : ∀ q ≤ 100, N1 + X.card + q < nn N1 X := fun q hq => by simp only [nn]; omega
  have S : ∀ (y : ℝ) (q : ℕ), q ≤ 99 → TL (pt y) (pt (1 : ℝ)) (vec N1 M1 X C (.inl ((N1 + X.card + q : ℕ) : ZMod (nn N1 X)))) = (y - (N1 + q)) * (y - (N1 + q + 1)) := by
    intro y q hq
    rw [T_side (by have := lt (q + 1) (by omega); omega), big q (by omega), show N1 + X.card + q + 1 = N1 + X.card + (q + 1) by omega, big (q + 1) (by omega)]
    push_cast; ring
  -- the column of x
  have x0 : (0 : ℝ) < x := (hg x hx).1
  have x1 : x < N1 := (hg x hx).2.1
  obtain ⟨t, ht, e⟩ := col_surj hg (x := x) (Or.inl hx)
  have t1 : 1 ≤ t := by
    by_contra c
    have c : t = 0 := by omega
    obtain ⟨u, hu, eu⟩ := col_surj hg (x := 0) (Or.inr ⟨0, by omega, by simp⟩)
    rcases Nat.eq_zero_or_pos u with a | a
    · rw [a, ← c, e] at eu; linarith
    · have := col_mono hg a hu
      rw [eu, ← c, e] at this; linarith
  have t2 : t + 1 < nn N1 X := by
    by_contra c
    have h3 := lt 100 le_rfl
    have : N1 + X.card + 1 < t := by simp only [nn] at c ht ⊢; omega
    have := col_mono hg this ht
    rw [big 1 (by omega), e] at this
    push_cast at this; linarith
  obtain ⟨s, s0, hs⟩ := ratio0 hg L (fun v j => hw (σ v) j) B hB' t1 t2 (.inl ((N1 + X.card + 10 : ℕ) : ZMod (nn N1 X))) (by
    rw [e, S _ _ (by omega)]
    exact mul_ne_zero (by push_cast; intro h; linarith) (by push_cast; intro h; linarith))
  obtain ⟨s', s0', hs'⟩ := ratio0 hg L (fun v j => hw (σ v) j) B hB' (t := N1 + X.card + 1) (by omega) (by have := lt 2 (by omega); omega) (.inl ((N1 + X.card + 10 : ℕ) : ZMod (nn N1 X))) (by
    rw [S _ _ (by omega), big 1 (by omega)]
    exact mul_ne_zero (by push_cast; intro h; linarith) (by push_cast; intro h; linarith))
  rw [e] at hs
  rw [big 1 (by omega)] at hs'
  -- rho (x-c)(x-c-1) in L
  have R : ∀ q : ℕ, 10 ≤ q → q ≤ 99 → s' / s * ((x - (N1 + q)) * (x - (N1 + q + 1))) ∈ L := by
    intro q h1 h2
    have a := hs (.inl ((N1 + X.card + q : ℕ) : ZMod (nn N1 X)))
    have b := hs' (.inl ((N1 + X.card + q : ℕ) : ZMod (nn N1 X)))
    rw [S _ _ h2] at a b
    obtain ⟨M, hM⟩ : ∃ M, M = m (.inl ((N1 + X.card + q : ℕ) : ZMod (nn N1 X))) := ⟨_, rfl⟩
    have M0 : M ≠ 0 := by rw [hM]; exact (hB' _).1
    rw [← hM] at a b
    have q1 : (10 : ℝ) ≤ q := by exact_mod_cast h1
    have d1 : ((N1 : ℝ) + (1 : ℕ) - (N1 + q)) ≠ 0 := by push_cast; intro h; linarith
    have d2 : ((N1 : ℝ) + (1 : ℕ) - (N1 + q + 1)) ≠ 0 := by push_cast; intro h; linarith
    have dL : ((N1 : ℝ) + (1 : ℕ) - (N1 + q)) * ((N1 : ℝ) + (1 : ℕ) - (N1 + q + 1)) ∈ L := by
      have u1 : (N1 : ℝ) ∈ L := natCast_mem L _
      have u2 : (q : ℝ) ∈ L := natCast_mem L _
      have u3 : ((1 : ℕ) : ℝ) ∈ L := natCast_mem L _
      exact L.mul_mem (L.sub_mem (L.add_mem u1 u3) (L.add_mem u1 u2)) (L.sub_mem (L.add_mem u1 u3) (L.add_mem (L.add_mem u1 u2) L.one_mem))
    have := L.mul_mem (L.div_mem a b) dL
    convert this using 1
    field_simp
  have r10 := R 10 le_rfl (by omega)
  have r11 := R 11 (by omega) (by omega)
  have r12 := R 12 (by omega) (by omega)
  have two : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2
  have rho : s' / s ∈ L := by
    have := L.div_mem (L.sub_mem (L.sub_mem r10 r11) (L.sub_mem r11 r12)) two
    convert this using 1
    push_cast; ring
  have rho0 : s' / s ≠ 0 := div_ne_zero s0' s0
  have : x = (s' / s * ((x - (N1 + (10 : ℕ))) * (x - (N1 + (10 : ℕ) + 1))) - s' / s * ((x - (N1 + (11 : ℕ))) * (x - (N1 + (11 : ℕ) + 1)))) / (s' / s) / 2 + ((N1 + 11 : ℕ) : ℝ) := by
    generalize s' / s = ρ at rho0
    push_cast; field_simp; ring
  rw [this]
  exact L.add_mem (L.div_mem (L.div_mem (L.sub_mem r10 r11) rho) two) (natCast_mem L _)

end

/-- the same for the polytope `PT4.Cls.Qc` on the common vertex set -/
theorem down_c {ι : Type} {N1 M1 c : ℕ} {X : Finset ℝ} {C : ι → Ell} (hA : PT4.Cls.Sys0 N1 M1 X C) (h : X.card = c) {κ : Type} {w : κ → Fin 4 → ℝ}
    {σ : PT4.Cls.VV ι N1 M1 c ≃ κ} (hq : PU6.IsProjIso (PT4.Cls.Qc N1 M1 c X C h) w σ) (L : Subfield ℝ) (hw : ∀ i j, w i j ∈ L) : ∀ x ∈ X, x ∈ L := by
  subst h
  exact down0 hA hq L hw

end PT4.Eng
