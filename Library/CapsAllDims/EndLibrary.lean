/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Base

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. Let theta = 2 pi / n. S_k is the real vector space (R^2)^k x R; a point is y = (y_1, ..., y_k; h) (the Lean places are 0, ..., k-1). A cell is a k-tuple t of residues modulo n. For a residue s let d_s(z) = cos(s theta) z_0 + sin(s theta) z_1 on R^2. The form of the cell t is T_t(y) = h - sum over l of d_(t_l)(y_l). The centre is ctr = (0; 1), so T_t(ctr) = 1. The vertex j of the polygon l is p(l,j): its component in the plane l is (cos(j theta + theta/2), sin(j theta + theta/2)), its other plane components are 0, and h = cos(theta/2). By TT_pv, T_t(p(l,j)) = A(t_l - j) with A(m) = cos(theta/2) - cos(m theta - theta/2), and by A_sign (for n >= 7) A(m) >= 0 with equality exactly for m = 0 and m = 1.

finrank_Sp. dim S_k = 2k + 1, by the dimensions of products.

cos_half_pos. For n >= 7, cos(theta/2) > 0, because theta/2 < pi/2.

two_planes. Let i and j be different places and y = r p(i,a) = s p(j,b). The component of y in the plane i is 0 by the second expression, and it is r times a unit vector by the first one. So r = 0 and y = 0.

form_eq. Let phi be a linear form on S_k that is 0 at p(l,t_l) and p(l,t_l - 1) for each place l. Write i_l for the inclusion of the plane l, and let a = t_l theta and b = theta/2. The two vertices are i_l(cos b e + sin b e') + cos b ctr and i_l(cos b e - sin b e') + cos b ctr with e = (cos a, sin a), e' = (-sin a, cos a) (for the second one the angle of t_l - 1 is a - theta up to a multiple of 2 pi). The sum of the two equations is 2 cos b (phi(i_l e) + phi(ctr)) = 0, and cos b > 0, so phi(i_l e) = -phi(ctr). The difference is 2 sin b phi(i_l e') = 0, and sin b > 0, so phi(i_l e') = 0. Each z in R^2 is d_(t_l)(z) e + (...) e', so phi(i_l z) = -phi(ctr) d_(t_l)(z). Since y = sum of i_l(y_l) + h ctr, addition over l gives phi(y) = phi(ctr) (h - sum of d_(t_l)(y_l)) = phi(ctr) T_t(y).

form_pos. Let phi have at all polygon vertices values >= 0 and the same zeros as T_t. T_t is 0 at p(l,t_l) and p(l,t_l - 1), because A(0) = A(1) = 0. So phi has these zeros, and form_eq gives phi = phi(ctr) T_t. Take a place i. T_t(p(i,t_i + 1)) = A(-1) > 0, because -1 is neither 0 nor 1 modulo n for n >= 7. So phi is not 0 there, it is >= 0, hence positive. From phi = phi(ctr) T_t we get phi(ctr) > 0.

last_step. Let S and E' be real vector spaces, T_s (s in an index set) linear forms on S, and let some of the indices be valid. Let X_a be vectors of S with three properties: (K) a vector y that is 0 under each valid T_s with T_s(X_a) = 0 is a multiple of X_a; (N) T_s(X_a) >= 0 for valid s; (Z) for each a some valid s has T_s(X_a) not 0. Let Theta be a linear isomorphism from S to E', F_s linear forms on E' and mu_s > 0 for valid s with F_s(Theta y) = mu_s T_s(y). Let x'_a be vectors of E' with F_s(x'_a) >= 0 and F_s(x'_a) = 0 exactly if T_s(X_a) = 0, for valid s. Take a, and y with Theta(y) = x'_a. If s is valid and T_s(X_a) = 0, then 0 = F_s(x'_a) = mu_s T_s(y), so T_s(y) = 0. By (K), y = c X_a, so x'_a = c Theta(X_a). By (Z) take a valid s with T_s(X_a) not 0; then T_s(X_a) > 0 and F_s(x'_a) > 0, and F_s(x'_a) = mu_s c T_s(X_a). So c > 0.

=== STATEMENTS
* finrank_Sp : For each natural number k, the real vector space S_k = (R^2)^k x R has dimension 2k + 1.
  Reader verdict: FAITHFUL
* two_planes : Let i and j be different places in {0, ..., k-1}, a and b residues modulo n, r and s real numbers and y in S_k with y = r p(i,a) and y = s p(j,b), where p(l,j) is the vertex j of the polygon in the plane l (with the height cos(pi/n) as last coordinate). Then y = 0. Here n is any natural number that is not 0.
  Reader verdict: FAITHFUL
* form_eq : Let n >= 7, t a cell (a k-tuple of residues modulo n) and phi a linear form on S_k with phi(p(l,t_l)) = 0 and phi(p(l,t_l - 1)) = 0 for each place l. Then phi(y) = phi(ctr) T_t(y) for each y in S_k, where ctr = (0; 1) and T_t(y) = h - sum over l of (cos(t_l theta) y_(l,0) + sin(t_l theta) y_(l,1)), theta = 2 pi / n.
  Reader verdict: FAITHFUL
* form_pos : Let n >= 7, t a cell and phi a linear form on S_k such that for each place l and each residue j: phi(p(l,j)) >= 0, and phi(p(l,j)) = 0 if and only if T_t(p(l,j)) = 0. Let there be at least one place i (so k >= 1). Then phi(ctr) > 0, and phi(y) = phi(ctr) T_t(y) for each y in S_k.
  Reader verdict: FAITHFUL
* last_step : Let S and E' be real vector spaces (no condition on the dimension), T_s linear forms on S for s in an index set, a subset of valid indices, and X_a vectors of S for a in a second index set. Assume: (1) for each a and y in S: if T_s(y) = 0 for each valid s with T_s(X_a) = 0, then y is a real multiple of X_a; (2) T_s(X_a) >= 0 for valid s and all a; (3) for each a there is a valid s with T_s(X_a) not 0. Let Theta be a linear isomorphism from S to E', let F_s be linear forms on E' and mu_s real numbers with mu_s > 0 and F_s(Theta(y)) = mu_s T_s(y) for valid s and all y. Let x'_a be vectors of E' with F_s(x'_a) >= 0 and (F_s(x'_a) = 0 if and only if T_s(X_a) = 0) for valid s and all a. Then there are real numbers c_a with c_a > 0 and x'_a = c_a Theta(X_a) for all a.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap PT4.Cap.Ker

theorem finrank_Sp (k : ℕ) : finrank ℝ (Sp k) = 2 * k + 1 := by
  simp [Sp, Module.finrank_prod, Module.finrank_pi_fintype, mul_comm]

section
variable {k n : ℕ} [NeZero n]

theorem cos_half_pos (hn : 7 ≤ n) : 0 < Real.cos (th n / 2) := (level_pos hn).2.2.2.2

omit [NeZero n] in
/-- polygon vertices of two different planes have no common multiple except 0 -/
theorem two_planes {i j : Fin k} (hij : i ≠ j) (a b : ZMod n) (r s : ℝ) (y : Sp k) (h1 : y = r • pv i a) (h2 : y = s • pv j b) : y = 0 := by
  have e0 : y.1 i = 0 := by rw [h2]; simp [pv, Pi.single_eq_of_ne hij]
  have e1 : y.1 i = r • ![Real.cos (ang a + th n / 2), Real.sin (ang a + th n / 2)] := by rw [h1]; simp [pv]
  have r0 : r = 0 := by
    by_contra hr
    rw [e0] at e1
    have c0 := congrFun e1 0
    have c1 := congrFun e1 1
    simp [hr] at c0 c1
    have := Real.sin_sq_add_cos_sq (ang a + th n / 2)
    rw [c0, c1] at this; norm_num at this
  rw [h1, r0, zero_smul]

/-- a form that kills the two vertices of each polygon on the cell t is a multiple of the form of t -/
theorem form_eq (hn : 7 ≤ n) (t : Ce k n) (φ : Dual ℝ (Sp k)) (h : ∀ l, φ (pv l (t l)) = 0 ∧ φ (pv l (t l - 1)) = 0) (y : Sp k) : φ y = φ (ctrS k) * TT t y := by
  have cp := cos_half_pos hn
  have sp := sin_th2 (n := n) (by omega)
  let ι : Fin k → (Fin 2 → ℝ) → Sp k := fun l z => (Pi.single l z, 0)
  have ia : ∀ l z z', ι l (z + z') = ι l z + ι l z' := fun l z z' => by simp [ι, Pi.single_add]
  have im : ∀ l (c : ℝ) z, ι l (c • z) = c • ι l z := fun l c z => by simp [ι, Pi.single_smul]
  have pvE : ∀ l j, pv (n := n) l j = ι l ![Real.cos (ang j + th n / 2), Real.sin (ang j + th n / 2)] + Real.cos (th n / 2) • ctrS k := fun l j => by simp [ι, pv, ctrS]
  -- one plane
  have pl : ∀ l z, φ (ι l z) = -(φ (ctrS k)) * dt (t l) z := by
    intro l z
    obtain ⟨h1, h2⟩ := h l
    rw [pvE, map_add, map_smul, smul_eq_mul] at h1 h2
    have e2 : ![Real.cos (ang (t l - 1) + th n / 2), Real.sin (ang (t l - 1) + th n / 2)] = ![Real.cos (ang (t l) - th n / 2), Real.sin (ang (t l) - th n / 2)] := by
      have a1 := cos_add' (t l) (-1)
      have a2 := sin_add' (t l) (-1)
      obtain ⟨M, hM⟩ := ang_add (t l) (-1)
      have hM' : ang (t l - 1) + th n / 2 = (ang (t l) - th n / 2) + M * (2 * Real.pi) := by
        rw [sub_eq_add_neg]; push_cast at hM; rw [hM]; ring
      rw [hM', Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    rw [e2] at h2
    obtain ⟨a, ha⟩ : ∃ a, a = ang (t l) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = th n / 2 := ⟨_, rfl⟩
    rw [← ha, ← hb] at h1 h2
    rw [← hb] at cp sp
    have d1 : ![Real.cos (a + b), Real.sin (a + b)] = Real.cos b • ![Real.cos a, Real.sin a] + Real.sin b • ![-Real.sin a, Real.cos a] := by
      rw [Real.cos_add, Real.sin_add]; funext e; fin_cases e <;> simp <;> ring
    have d2 : ![Real.cos (a - b), Real.sin (a - b)] = Real.cos b • ![Real.cos a, Real.sin a] + (-Real.sin b) • ![-Real.sin a, Real.cos a] := by
      rw [Real.cos_sub, Real.sin_sub]; funext e; fin_cases e <;> simp <;> ring
    rw [d1, ia, im, im, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    rw [d2, ia, im, im, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
    have k1 : φ (ι l ![Real.cos a, Real.sin a]) = -φ (ctrS k) := by
      have : Real.cos b * (φ (ι l ![Real.cos a, Real.sin a]) + φ (ctrS k)) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left cp.ne']
    have k2 : φ (ι l ![-Real.sin a, Real.cos a]) = 0 := by
      have : Real.sin b * φ (ι l ![-Real.sin a, Real.cos a]) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left sp.ne'
    have dz : z = (Real.cos a * z 0 + Real.sin a * z 1) • ![Real.cos a, Real.sin a] + (-Real.sin a * z 0 + Real.cos a * z 1) • ![-Real.sin a, Real.cos a] := by
      have q := Real.sin_sq_add_cos_sq a
      funext e
      fin_cases e
      · simp; linear_combination (-z 0) * q
      · simp; linear_combination (-z 1) * q
    conv_lhs => rw [dz]
    rw [ia, im, im, map_add, map_smul, map_smul, k1, k2, dt_apply, ← ha]
    simp only [smul_eq_mul]; ring
  have hy : y = (∑ l, ι l (y.1 l)) + y.2 • ctrS k := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum]
      simp only [ι, ctrS, Prod.smul_fst, smul_zero, add_zero]
      exact (Finset.univ_sum_single y.1).symm
    · rw [Prod.snd_add, Prod.snd_sum]; simp [ι, ctrS]
  conv_lhs => rw [hy]
  rw [map_add, map_sum, map_smul, smul_eq_mul, TT_apply, Finset.sum_congr rfl fun l _ => pl l (y.1 l), ← Finset.mul_sum]
  ring

/-- a form with the zeros and signs of T(t) at the polygon vertices is a positive multiple of T(t) -/
theorem form_pos (hn : 7 ≤ n) (t : Ce k n) (φ : Dual ℝ (Sp k)) (h : ∀ (l : Fin k) (j : ZMod n), 0 ≤ φ (pv l j) ∧ (φ (pv l j) = 0 ↔ TT t (pv l j) = 0)) (i : Fin k) :
    0 < φ (ctrS k) ∧ ∀ y, φ y = φ (ctrS k) * TT t y := by
  have z : ∀ l, TT t (pv l (t l)) = 0 ∧ TT t (pv l (t l - 1)) = 0 := fun l =>
    ⟨by rw [TT_pv]; exact (A_sign hn _).2.2 (.inl (sub_self _)), by rw [TT_pv]; exact (A_sign hn _).2.2 (.inr (sub_sub_cancel _ _))⟩
  have e := form_eq hn t φ fun l => ⟨(h l _).2.2 (z l).1, (h l _).2.2 (z l).2⟩
  refine ⟨?_, e⟩
  have p0 : 0 ≤ TT t (pv i (t i + 1)) := by rw [TT_pv]; exact (A_sign hn _).1
  have p1 : TT t (pv i (t i + 1)) ≠ 0 := by
    rw [TT_pv]
    intro h0
    have two : ((2 : ℕ) : ZMod n) ≠ 0 := by
      intro e; have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 n).1 e); omega
    have one : ((1 : ℕ) : ZMod n) ≠ 0 := by
      intro e; have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 1 n).1 e); omega
    rcases (A_sign hn _).2.1 h0 with e | e
    · apply one; push_cast; linear_combination -e
    · apply two; push_cast; linear_combination -e
  have p2 := lt_of_le_of_ne p0 p1.symm
  have q0 := (h i (t i + 1)).1
  have q1 : φ (pv i (t i + 1)) ≠ 0 := fun h0 => p1 ((h i _).2.1 h0)
  have q2 := lt_of_le_of_ne q0 q1.symm
  rw [e] at q2
  exact (mul_pos_iff_of_pos_right p2).1 q2

end

/-- the last step: a linear isomorphism that carries the valid forms to positive multiples carries every listed vector to its partner -/
theorem last_step {S E' Λ V : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup E'] [Module ℝ E'] (T : Λ → Dual ℝ S) (ok : Λ → Prop) (X : V → S)
    (ker : ∀ a y, (∀ s, ok s → T s (X a) = 0 → T s y = 0) → ∃ r : ℝ, y = r • X a) (nn : ∀ s, ok s → ∀ a, 0 ≤ T s (X a)) (nz : ∀ a, ∃ s, ok s ∧ T s (X a) ≠ 0)
    (Θ : S ≃ₗ[ℝ] E') (F : Λ → Dual ℝ E') (μ : Λ → ℝ) (hμ : ∀ s, ok s → 0 < μ s) (hF : ∀ s, ok s → ∀ y, F s (Θ y) = μ s * T s y)
    (x' : V → E') (H : ∀ s, ok s → ∀ a, 0 ≤ F s (x' a) ∧ (F s (x' a) = 0 ↔ T s (X a) = 0)) : ∃ c : V → ℝ, ∀ a, 0 < c a ∧ x' a = c a • Θ (X a) := by
  have main : ∀ a, ∃ c : ℝ, 0 < c ∧ x' a = c • Θ (X a) := by
    intro a
    obtain ⟨y, hy⟩ : ∃ y, Θ y = x' a := Θ.surjective _
    have h1 : ∀ s, ok s → F s (x' a) = μ s * T s y := fun s hs => by rw [← hy, hF s hs]
    obtain ⟨c, hc⟩ := ker a y fun s hs h0 => by
      have a1 := (H s hs a).2.2 h0
      rw [h1 s hs] at a1
      exact (mul_eq_zero.1 a1).resolve_left (hμ s hs).ne'
    refine ⟨c, ?_, by rw [← hy, hc, map_smul]⟩
    obtain ⟨s, hs, hi⟩ := nz a
    have p1 := lt_of_le_of_ne (H s hs a).1 (fun e => hi ((H s hs a).2.1 e.symm))
    have p2 := lt_of_le_of_ne (nn s hs a) (Ne.symm hi)
    rw [h1 s hs, hc, map_smul, smul_eq_mul] at p1
    exact (mul_pos_iff_of_pos_right p2).1 ((mul_pos_iff_of_pos_left (hμ s hs)).1 p1)
  choose c hc using main
  exact ⟨c, hc⟩

end PT4.Dim

#print axioms PT4.Dim.form_pos
#print axioms PT4.Dim.last_step
#print axioms PT4.Dim.two_planes
#print axioms PT4.Dim.finrank_Sp
