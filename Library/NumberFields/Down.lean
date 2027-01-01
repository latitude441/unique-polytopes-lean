/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.Exist

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The result field_iff is the last sentence of the printed Theorem 10.2 (Projectively unique polytopes in every dimension at least four: their number and their fields of realization) for the arithmetic systems defined below, with projective uniqueness as a hypothesis.

Objects. An arithmetic system (ArithSys) consists of natural numbers N1, M1, a finite set X of real numbers and a family C of caps. Here each x in X satisfies 0 < x < N1 and is not an integer, and each cap is an ellipse la (x - c)^2 + mu (z - d)^2 - rho with la, mu, rho > 0. Its conditions are: the caps are positive for x >= N1 or z >= M1; each cap is negative at some cell (a cell is a pair of a column in X or 0, ..., N1 and an integer row 0, ..., M1); two different caps are not negative at the same cell, and one cap is positive where another one is negative; each cap is known from its zeros at the cells, up to a factor; and the caps fix the points over X once the points over the integers are the points of the parabola. The proofs in this file use the first condition only, through the numbering of the columns, and field_iff uses the existence theorem for the polytope of the system.
The columns x_0 < x_1 < ... < x_(nn-1) are the numbers of X and the integers 0, ..., N1 + 100. The rows are 0, ..., M1 + 100. A vector e of R^5 is the function e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2, and the form of the cell (x,z), written T(x,z), is its value at (x,z). The polytope pol has the following vertices: the side c of the column polygon, for c + 1 < nn the function (x - x_c)(x - x_(c+1)); the side r of the row polygon, the function (z - r)(z - r - 1); one closing side for each polygon; and the caps. The vertex v in R^4 is the vector vec(v) divided by its value under a positive linear form hgt, without the coordinate 0.

proj_L. A subfield L of R is a subspace of the L-vector space R, so there is an L-linear map pi from R to L with pi(x) = x for x in L. As a map into R it is additive, and pi(xa) = pi(x) a for a in L.

T_side, T_side'. Insert the coefficients of the side into T(x,z).

dual5, form_at. A linear form is the sum of its values at the basis vectors times the coordinates.

cov. Let phi be a linear form on R^5 with coefficients phi_0, ..., phi_4, and let 1 <= t, t + 1 < nn. Suppose that phi is 0 at the sides t-1 and t of the columns and at the sides 0 and 1 of the rows. The first two equations are x_(t-1) x_t phi_0 - (x_(t-1) + x_t) phi_1 + phi_2 = 0 and x_t x_(t+1) phi_0 - (x_t + x_(t+1)) phi_1 + phi_2 = 0. Their difference is (x_(t+1) - x_(t-1))(x_t phi_0 - phi_1) = 0, so phi_1 = x_t phi_0 and then phi_2 = x_t^2 phi_0. The other two are -phi_3 + phi_4 = 0 and 2 phi_0 - 3 phi_3 + phi_4 = 0, so phi_3 = phi_4 = phi_0. So phi = phi_0 T(x_t, 1).

ratio. Let w be a family of points of R^4 with all coordinates in L, and let B be a linear bijection from R x R^4 to R^5 with B(1, w_v) = m_v vec(v), m_v not 0. Let T0 = T(x_t, 1) and psi = T0 composed with B, so psi(1, w_v) = m_v T0(vec(v)). Let v0 be a vertex with T0(vec(v0)) not 0, and s = psi(1, w_(v0)), which is not 0. Let psi' be the linear form on R x R^4 whose coefficients are pi(psi(1,0)/s) and pi(psi(0,e_k)/s). Since the coordinates of w_v are in L and pi is L-linear, form_at gives psi'(1, w_v) = pi(psi(1, w_v)/s) for all v. So psi'(1, w_v) = 0 whenever T0(vec(v)) = 0. In particular psi' composed with the inverse of B is 0 at the sides t-1, t of the columns and 0, 1 of the rows, because T0 is 0 there (T_side, T_side'). By cov it is k T0, so psi'(1, w_v) = k psi(1, w_v) for all v. At v0 the left side is pi(1) = 1, so k s = 1. So m_v T0(vec(v))/s = psi'(1, w_v) = pi(psi(1, w_v)/s), and this is in L.

down. Let w be a projective image of pol with all coordinates in L, and x in X. The projective map and the linear map between the coordinates of R x R^4 and R^5 give B and m_v as in ratio, with m_v not 0. Let x = x_t; then 0 < x < N1 gives 1 <= t and t + 1 < nn. The columns with the values N1, ..., N1 + 100 are consecutive (col_big). Use ratio for the column x, with a factor s, and for the column N1 + 1, with a factor s'. At the side between N1 + q and N1 + q + 1, 10 <= q <= 99, this gives that m_v (x - c)(x - c - 1)/s and m_v (N1 + 1 - c)(N1 - c)/s' are in L, with c = N1 + q. The second factor (N1 + 1 - c)(N1 - c) is an integer that is not 0. So with rho = s'/s the number r_q = rho (x - c)(x - c - 1) is in L. The second difference r_10 - 2 r_11 + r_12 is 2 rho, so rho is in L, and rho is not 0. The first difference is r_10 - r_11 = 2 rho (x - N1 - 11). So x is in L.

field_iff. Let the index set of the caps be finite and pol projectively unique. If a polytope w with all coordinates in L is combinatorially equivalent to pol, then it is a projective image of pol, and down gives that X is contained in L. Conversely, if X is contained in L, then by the existence theorem (exist) pol is a polytope and has all its coordinates in L.

The other results of the file.
If a projective image of the points `pol` of an arithmetic system has all coordinates in a subfield L of R, then L contains X. With the projective uniqueness of `pol` this gives: `pol` has a realization with all coordinates in L if and only if X is in L.
Let w be the image, homogenized: a linear bijection carries the vector V of each vertex v to a positive multiple 1/m(v) of (1,w(v)). For a column number x and a row r, the linear form T(x,r) is up to a factor the only one that is 0 at the two sides of A at x and the two sides of B at r. Carried to the coordinates of w, its coefficients solve linear equations over L; an L-linear projection R -> L with 1 -> 1, applied to the form with value 1 at a vertex v0, gives a solution with value 1 at v0, so the same form. So m(v)T(x,r)(v)/s(x) is in L for all v, with a number s(x) not 0. For x0 = N1+1 and the side v of the columns c, c+1 (c > N1+1 an integer) T(x0,r)(v) is an integer not 0, so m(v)/s(x0) is in L, and so rho (x-c)(x-c-1) is in L with rho = s(x0)/s(x). For c, c+1, c+2 the second difference is 2 rho, the first differences then give x in L.

Notes on the statements. `PU6.IsProjIso`, `PU6.ProjectivelyUnique`, `PU6.CombEquiv`, `PU6.IsPolytope` are the definitions. `field_iff` has the projective uniqueness of `pol` as a hypothesis (it is the work of pt-univ-red); `down` has no hypothesis of this kind.

=== STATEMENTS
* proj_L : For each subfield L of R there is a function pi from R to R with these properties: pi(x) is in L for all x; pi(x) = x for x in L; pi(x + y) = pi(x) + pi(y) for all x, y; pi(xa) = pi(x) a for all a in L and all real x.
  Reader verdict: FAITHFUL
* T_side : For a natural number c with c + 1 < N1 + |X| + 101 and all real x, z: the form T(x,z) has the value (x - x_c)(x - x_(c+1)) at the vector of the side c of the column polygon, where x_c is the column number c. T(x,z)(e) = e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2. No condition on X or on the caps.
  Reader verdict: FAITHFUL
* T_side' : For a natural number c with c + 1 < M1 + 101 and all real x, z: T(x,z) has the value (z - c)(z - (c + 1)) at the vector of the side c of the row polygon. No condition on X or on the caps.
  Reader verdict: FAITHFUL
* dual5 : For each linear form phi on R^5 and each e in R^5: phi(e) = e_0 phi(b_0) + e_1 phi(b_1) + e_2 phi(b_2) + e_3 phi(b_3) + e_4 phi(b_4), where b_0, ..., b_4 is the standard basis.
  Reader verdict: FAITHFUL
* cov : Let N1, M1, X, C be an arithmetic system (ArithSys), let 1 <= t and t + 1 < N1 + |X| + 101, and let phi be a linear form on R^5 that is 0 at the vectors of the sides t-1 and t of the column polygon and of the sides 0 and 1 of the row polygon. Then phi = phi(b_0) T(x_t, 1), where b_0 is the first standard basis vector and x_t the column number t.
  Reader verdict: FAITHFUL
* form_at : For each linear form psi on R x R^4 and each y in R^4: psi(1, y) = psi(1, 0) + sum over k = 0, ..., 3 of psi(0, b_k) y_k, where b_k is the standard basis of R^4.
  Reader verdict: FAITHFUL
* ratio : Let N1, M1, X, C be an arithmetic system, L a subfield of R, w a family of points of R^4 indexed by the vertices of the system with all coordinates in L, B a linear bijection from R x R^4 to R^5 and m_v real numbers with m_v not 0 and B(1, w_v) = m_v vec(v) for all vertices v. Let 1 <= t, t + 1 < N1 + |X| + 101, and let v0 be a vertex with T(x_t, 1)(vec(v0)) not 0. Then there is a real number s, not 0, such that m_v T(x_t, 1)(vec(v))/s is in L for all vertices v.
  Reader verdict: FAITHFUL
* field_iff : Let N1, M1, X, C be an arithmetic system with a finite index set of caps, and let its polytope pol be projectively unique (a hypothesis here). For each subfield L of R: there is a polytope w in R^4 (a finite family of points) that is combinatorially equivalent to pol and has all coordinates in L if and only if every x in X is in L. The rows of the system are integers only, and the caps are ellipses with axes parallel to the coordinate axes.
  Reader verdict: FAITHFUL
* down : If a projective image of the polytope pol of an arithmetic system has all coordinates in a subfield L of R, then X is contained in L (down).
-/

/-! # Number fields: down

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red

namespace PT4.Arith

/-- an L-linear projection of R onto L -/
theorem proj_L (L : Subfield ℝ) : ∃ π : ℝ → ℝ, (∀ x, π x ∈ L) ∧ (∀ x ∈ L, π x = x) ∧ (∀ x y, π (x + y) = π x + π y) ∧ ∀ a ∈ L, ∀ x, π (x * a) = π x * a := by
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L ℝ) (LinearMap.ker_eq_bot.2 (algebraMap L ℝ).injective)
  refine ⟨fun x => ((p x : L) : ℝ), fun x => (p x).2, fun x hx => ?_, fun x y => ?_, fun a ha x => ?_⟩
  · have := LinearMap.congr_fun hp ⟨x, hx⟩
    exact congrArg Subtype.val this
  · show ((p (x + y) : L) : ℝ) = _
    rw [map_add]; rfl
  · have : x * a = (⟨a, ha⟩ : L) • x := by rw [Subfield.smul_def, smul_eq_mul, mul_comm]
    show ((p (x * a) : L) : ℝ) = _
    rw [this, map_smul, smul_eq_mul, mul_comm]; rfl

section

variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}

/-- T of a side of A between the columns c, c+1 -/
theorem T_side {c : ℕ} (hc : c + 1 < nn N1 X) (x z : ℝ) :
    TL (pt x) (pt z) (vec N1 M1 X C (.inl (c : ZMod (nn N1 X)))) = (x - col N1 X c) * (x - col N1 X (c + 1)) := by
  rw [TL_apply]
  simp only [PT4.Red.T, pt, vec, vt (by omega : c < nn N1 X), side, hc, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem T_side' {c : ℕ} (hc : c + 1 < mm M1) (x z : ℝ) :
    TL (pt x) (pt z) (vec N1 M1 X C (.inr (.inl (c : ZMod (mm M1))))) = (z - c) * (z - (c + 1)) := by
  rw [TL_apply]
  simp only [PT4.Red.T, pt, vec, vr (by omega : c < mm M1), side, hc, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  push_cast; ring

theorem dual5 (φ : Dual ℝ (Fin 5 → ℝ)) (e : Fin 5 → ℝ) :
    φ e = e 0 * φ (Pi.single 0 1) + e 1 * φ (Pi.single 1 1) + e 2 * φ (Pi.single 2 1) + e 3 * φ (Pi.single 3 1) + e 4 * φ (Pi.single 4 1) := by
  have h5 : e = ∑ i : Fin 5, e i • (Pi.single i (1 : ℝ) : Fin 5 → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h5, map_sum]
  simp only [map_smul, smul_eq_mul, Fin.sum_univ_five]

/-- the form of a cell is known from its four sides, up to a factor -/
theorem cov (hA : ArithSys N1 M1 X C) {t : ℕ} (h1 : 1 ≤ t) (h2 : t + 1 < nn N1 X) (φ : Dual ℝ (Fin 5 → ℝ))
    (a1 : φ (vec N1 M1 X C (.inl ((t - 1 : ℕ) : ZMod (nn N1 X)))) = 0) (a2 : φ (vec N1 M1 X C (.inl (t : ZMod (nn N1 X)))) = 0)
    (b1 : φ (vec N1 M1 X C (.inr (.inl ((0 : ℕ) : ZMod (mm M1))))) = 0) (b2 : φ (vec N1 M1 X C (.inr (.inl ((1 : ℕ) : ZMod (mm M1))))) = 0) :
    φ = φ (Pi.single 0 1) • TL (pt (col N1 X t)) (pt (1 : ℝ)) := by
  have m1 := col_mono hA.hX (by omega : t - 1 < t) (by omega)
  have m2 := col_mono hA.hX (by omega : t < t + 1) h2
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

/-- a linear form on R x R^4 at a point (1,y) -/
theorem form_at (ψ : Dual ℝ (ℝ × (Fin 4 → ℝ))) (y : Fin 4 → ℝ) : ψ (1, y) = ψ (1, 0) + ∑ k, ψ (0, Pi.single k 1) * y k := by
  have e : ((1, y) : ℝ × (Fin 4 → ℝ)) = (1, 0) + ∑ k, y k • ((0, Pi.single k 1) : ℝ × (Fin 4 → ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · ext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- the values of the form of the cell (x_t, 1) at the vertices of a realization over L are in L, up to one factor -/
theorem ratio (hA : ArithSys N1 M1 X C) (L : Subfield ℝ) {w : Vtx ι N1 M1 X → Fin 4 → ℝ} (hw : ∀ v j, w v j ∈ L) (B : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ))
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
  have K := cov hA h1 h2 (ψ' ∘ₗ B.symm.toLinearMap)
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
theorem down (hA : ArithSys N1 M1 X C) {κ : Type} {w : κ → Fin 4 → ℝ} {σ : Vtx ι N1 M1 X ≃ κ} (h : PU6.IsProjIso (pol N1 M1 X C) w σ)
    (L : Subfield ℝ) (hw : ∀ i j, w i j ∈ L) : ∀ x ∈ X, x ∈ L := by
  intro x hx
  have hg : Good N1 X := hA.hX
  obtain ⟨g, k, hk⟩ := h
  -- the linear bijection
  let B := g.symm.trans (tht hA)
  have hB : ∀ v, (k v)⁻¹ * (hgt N1 M1 X C (vec N1 M1 X C v))⁻¹ ≠ 0 ∧ B (1, w (σ v)) = ((k v)⁻¹ * (hgt N1 M1 X C (vec N1 M1 X C v))⁻¹) • vec N1 M1 X C v := by
    intro v
    have hp := (vec_pos hA v).ne'
    have hq := (hk v).1.ne'
    refine ⟨mul_ne_zero (inv_ne_zero hq) (inv_ne_zero hp), ?_⟩
    have e1 : ((1, w (σ v)) : ℝ × (Fin 4 → ℝ)) = (k v)⁻¹ • g (1, pol N1 M1 X C v) := by
      rw [(hk v).2, smul_smul, inv_mul_cancel₀ hq, one_smul]
    show tht hA (g.symm (1, w (σ v))) = _
    rw [e1, map_smul, LinearEquiv.symm_apply_apply, map_smul]
    have e2 : (hgt N1 M1 X C (vec N1 M1 X C v))⁻¹ • vec N1 M1 X C v = tht hA (1, pol N1 M1 X C v) := by
      rw [inv_smul_eq_iff₀ hp]; exact tht_pol hA v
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
  obtain ⟨s, s0, hs⟩ := ratio hA L (fun v j => hw (σ v) j) B hB' t1 t2 (.inl ((N1 + X.card + 10 : ℕ) : ZMod (nn N1 X))) (by
    rw [e, S _ _ (by omega)]
    exact mul_ne_zero (by push_cast; intro h; linarith) (by push_cast; intro h; linarith))
  obtain ⟨s', s0', hs'⟩ := ratio hA L (fun v j => hw (σ v) j) B hB' (t := N1 + X.card + 1) (by omega) (by have := lt 2 (by omega); omega) (.inl ((N1 + X.card + 10 : ℕ) : ZMod (nn N1 X))) (by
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

/-- with projective uniqueness: the subfields over which `pol` can be realized are the ones that contain X -/
theorem field_iff [Finite ι] (hA : ArithSys N1 M1 X C) (hU : PU6.ProjectivelyUnique (pol N1 M1 X C)) (L : Subfield ℝ) :
    (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), PU6.IsPolytope w ∧ PU6.CombEquiv (pol N1 M1 X C) w ∧ ∀ i j, w i j ∈ L) ↔ ∀ x ∈ X, x ∈ L := by
  constructor
  · rintro ⟨κ, _, w, h1, ⟨σ, h2⟩, h3⟩
    exact down hA (hU κ w h1 σ h2) L h3
  · intro h
    have E := exist hA
    exact ⟨Vtx ι N1 M1 X, Fintype.ofFinite _, pol N1 M1 X C, E.poly, ⟨Equiv.refl _, fun Z => by simp⟩, E.coord L h⟩

end

end PT4.Arith
