/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwentyOne.State
public import Library.TwentyOne.Model
public import Library.Hub.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The last theorem is the claim of Remark 1.3 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", which the paper does not prove.

Objects. A table T gives for each form f the list T_f of the vertices on it. A realization of T with nv vertices and a list fs of forms consists of vectors x_v and h_f in R^5 with h_f . x_v >= 0 for f in fs and v < nv, and with the value 0 exactly if v is in T_f. The table T21 has the 21 vertices 0, .., 20 and the 25 facets 0, .., 24, with the vertices
0: 0,1,3,6,7,8; 1: 0,2,3,9,10,11,12; 2: 0,2,6,8,9,13,14; 3: 1,3,5,7,8,10,15; 4: 0,3,8,13,14,15,16; 5: 0,3,9,10,11,13,17; 6: 1,11,13,14,17; 7: 3,10,13,14,15,16,17; 8: 4,5,10,11,18; 9: 1,4,5,9,11,12,13,18; 10: 1,4,7,9,12,13,14,18; 11: 1,5,7,10,11,15,19; 12: 1,7,11,14,16,17,19; 13: 10,11,15,16,17,19; 14: 4,6,7,8,15,18,19; 15: 7,12,14,16,18,19; 16: 0,1,2,3,4,5,20; 17: 0,1,2,6,20; 18: 1,4,6,7,20; 19: 2,3,4,5,10,20; 20: 2,6,8,9,12,14,16,20; 21: 4,6,18,20; 22: 4,10,18,20; 23: 2,10,11,12,18,20; 24: 6,8,12,15,16,18,19,20.
The table T22 has one more vertex, 21, on the facets 14, 18, 22, 24, and it does not use the form 21. "Geometric data" (Geo) are 21 points and 24 forms (all but the form 21) with the signs of T21; the points and forms together are called objects. An object is covered if it is not the form 22. For a linear bijection g of R^5 the objects can be moved: points by the inverse of g, forms by the pull-back along g, so that the products of forms and points do not change (pd).

prop. By the imported normal form, geometric data can be moved so that each covered object is a non-zero multiple of an explicit vector whose coordinates are polynomials in four real numbers x, P, Y, u; these numbers lie in the region 1 < x < u, P > 0, Y > u - 1, xu + P < x + u and satisfy four polynomial equations. By the imported elimination the four equations have only one solution in the region (one_state). So two sets of geometric data have the same x, P, Y, u, and their moved objects are multiples of the same vectors.

signs. Let a and b be a point and a form that are not incident. The products X_a . X_b and X'_a . X'_b are positive, and the second one is t_a t_b times the first one, after the moves. So t_a t_b > 0. For each vertex v some covered form f contains neither 0 nor v (a finite check of the table). So t_0 t_f > 0 and t_v t_f > 0, and t_0 t_v > 0.

finish. All t_v have the sign of t_0. If t_0 > 0, take the map g' after the inverse of g, with the factors t_v. If t_0 < 0, take its negative and the factors -t_v.

Uniqueness of T21 (unique21): use prop, signs, finish.
Uniqueness of T22 (unique22): forget the vertex 21, and use prop and signs. The form 22 is 0 at the four points 4, 10, 18, 20, which are linearly independent, so it is known up to a factor that is not 0 (prop4). The vertex 21 is on the four forms 14, 18, 22, 24, which are linearly independent, so it is known up to a factor that is not 0. The sign of the factor follows from the form 10, which is positive at the vertices 0 and 21. Then use finish. The linear independence of four vectors is shown by three test vectors that make their matrix triangular.

Re.z, Re.p. By definition.
indep5. The five points 14, 0, 3, 7, 1 and the forms 0, 3, 10, 6, 1: each form is positive at the point with the same position and is 0 at all points with a later position. (The form 0 contains 0, 3, 7, 1; the form 3 contains 3, 7, 1; the form 10 contains 7, 1; the form 6 contains 1.) So the matrix is triangular with a non-zero diagonal.
span_top. Five independent vectors span R^5.
hpoly. The points span R^5. The sum of all forms is positive at each vertex, since each vertex is off some facet. For a vertex v the sum of the forms that contain v is 0 at v. It is positive at each other vertex w, since some facet contains v and not w. These two properties of the table are finite checks.
hpu. Let x' be a family in a space E' of the dimension 5 such that each linear form H that is >= 0 on all x_v has a form H' on E' that is >= 0 on all x'_v with the same zeros. Identify E' with R^5. The forms h_f give forms h'_f, so x' is also a realization of the table, and the assumption on the table gives the linear bijection and the positive factors.
homog_all. For r = 0 use T21 or T22 with the realization from the imported file on the model: its coordinates are polynomials in a real root u of one polynomial, the root exists in a short interval by the change of the sign, and the signs of the products are checked with integer interval arithmetic. The conclusions of hpoly and hpu follow, with the uniqueness of T21 and T22. The step from r to r + 1 is the pyramid: one more vector outside the old space; it keeps the two properties, and the number of the vectors and the dimension grow by 1.
every_vertex_number_all_dim. For v = d + 17 or d + 18 put r = d - 4 in homog_all; v - r is 21 or 22. Divide by a positive form and choose a chart, to get a polytope in R^d. For v >= d + 19 use the theorem from the file on the large family.

=== STATEMENTS
* prop : Let X and X' be two sets of geometric data for T21: 21 points and 24 forms (without the form 21) in R^5, with the product 0 for incident pairs and a product > 0 for the other pairs of a point and a form. Then there are linear bijections g, g' of R^5 and real numbers t_a such that for each covered object a (all points and all forms except the forms 21 and 22): t_a is not 0, and the object a of X' moved by g' is t_a times the object a of X moved by g. (Points are moved by the inverse of g, forms by the pull-back along g.)
  Reader verdict: FAITHFUL
* signs : Let X, X', g, g', t be as in prop, with the conclusion of prop for all covered objects. Then t_a t_b > 0 for all covered a, b that are a point and a form (in any order) that are not incident, and t_0 t_v > 0 for each vertex v < 21.
  Reader verdict: FAITHFUL
* finish : Let nv be a natural number, x and x' sequences of vectors in R^5, g and g' linear bijections of R^5, t a sequence of real numbers with t_0 not 0, and for each v < nv let t_0 t_v > 0 and g'^(-1)(x'_v) = t_v g^(-1)(x_v). Then there are a linear bijection e of R^5 and numbers c_v with c_v > 0 and x'_v = c_v e(x_v) for all v < nv.
  Reader verdict: FAITHFUL
* Re.z : If (x, h) is a realization of the table T with nv vertices and the forms fs, f is in fs, v < nv, and v is in the list T_f, then h_f . x_v = 0.
  Reader verdict: FAITHFUL
* Re.p : If (x, h) is a realization of the table T with nv vertices and the forms fs, f is in fs, v < nv, and v is not in the list T_f, then h_f . x_v > 0.
  Reader verdict: FAITHFUL
* pd : For a linear bijection g of R^5 and f, v in R^5: the pull-back of f along g, paired with g^(-1)(v), is f . v.
  Reader verdict: FAITHFUL
* indep5 : For geometric data for T21 the five points 14, 0, 3, 7, 1 are linearly independent.
  Reader verdict: FAITHFUL
* span_top : If the points x and forms h, joined to one list, are geometric data for T21, and nv >= 21, then the vectors x_v with v < nv span R^5.
  Reader verdict: FAITHFUL
* hpoly : Let T be a table, nv a number and fs a list of forms such that (1) nv >= 21, all forms f < 25 except possibly 21 are in fs, and their lists agree with T21 on the vertices < 21; (2) for each vertex v < nv some f in fs does not contain v, and for different v, w < nv some f in fs contains v and not w. If (x, h) is a realization, then the family x_v, v < nv, spans R^5, some linear form is positive on all of it, and for each v some linear form is 0 at x_v and positive at the other x_w.
  Reader verdict: FAITHFUL
* hpu : Let T, nv, fs be such that for any two realizations (x, h), (x', h') there are a linear bijection e of R^5 and numbers c_v > 0 with x'_v = c_v e(x_v) for all v < nv. If (x, h) is a realization, then the family x_v, v < nv, is projectively unique in the homogeneous sense: for each finite-dimensional real space E' of the dimension 5 and each family x' in E' such that for each linear form H on R^5 with H(x_v) >= 0 for all v there is a linear form H' on E' with H'(x'_v) >= 0 for all v, and H'(x'_v) = 0 if and only if H(x_v) = 0, there are a linear bijection g from R^5 to E' and numbers k_v > 0 with x'_v = k_v g(x_v).
  Reader verdict: FAITHFUL
* homog_all : For each natural number r and v = 21 or v = 22 there are a finite set of v + r labels, a real vector space of the dimension 4 + r + 1 and a family of vectors in it with these labels that has the property in the conclusion of hpoly (it spans, lies in an open half-space, and each member is exposed) and is projectively unique in the homogeneous sense of hpu.
  Reader verdict: FAITHFUL
* every_vertex_number_all_dim : For all natural numbers d >= 4 and v >= d + 17 there are v labelled points in R^d that are the vertices of a polytope (their affine span is R^d and they are convexly independent) and that are projectively unique: each polytope in R^d with the same faces under a bijection of the labels is the image of this one under a projective map that is given by a linear bijection of R x R^d with positive factors.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4

namespace T21

open H

/-- points and forms in one list -/
def jn (x h : ℕ → E5) (a : ℕ) : E5 := if a < 50 then x a else h (a - 50)

/-- both tables contain the table that `Geo` uses -/
def redOk (T : List (List Nat)) (nv : Nat) (fs : List Nat) : Bool :=
  decide (21 ≤ nv) && (List.range 25).all fun f => decide (f = 21) || (fs.contains f && (List.range 21).all fun v => (T.getD f []).contains v == (Tab.getD f []).contains v)

theorem geoOf {T : List (List Nat)} {nv : Nat} {fs : List Nat} (hr : redOk T nv fs = true) {x h : ℕ → E5} (R : Re T nv fs x h) : Geo (jn x h) := by
  simp only [redOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hr
  obtain ⟨hn, hr⟩ := hr
  have key : ∀ a b, okV a = true → okF b = true → (Tab.getD (b - 50) []).contains a = (T.getD (b - 50) []).contains a ∧ (b - 50) ∈ fs ∧ a < nv ∧ jn x h a = x a ∧ jn x h b = h (b - 50) := by
    intro a b ha hb
    simp only [okV, decide_eq_true_eq] at ha
    simp only [okF, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hb
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    have h4 := (hr (b - 50) (by omega)).resolve_left (by omega)
    refine ⟨?_, h4.1, by omega, ?_, ?_⟩
    · have := h4.2 a ha
      rw [Bool.eq_iff_iff]
      simpa using (this.symm)
    · simp only [jn, show a < 50 by omega, ite_true]
    · simp only [jn, show ¬ b < 50 by omega, ite_false]
  have kz : ∀ a b, okV a = true → okF b = true → (Tab.getD (b - 50) []).contains a = true → jn x h b ⬝ᵥ jn x h a = 0 := by
    intro a b ha hb hc
    obtain ⟨k1, k2, k3, k4, k5⟩ := key a b ha hb
    rw [k4, k5]; exact (R _ k2 _ k3).2.mpr (k1 ▸ hc)
  have kp : ∀ a b, okV a = true → okF b = true → (Tab.getD (b - 50) []).contains a = false → 0 < jn x h b ⬝ᵥ jn x h a := by
    intro a b ha hb hc
    obtain ⟨k1, k2, k3, k4, k5⟩ := key a b ha hb
    rw [k4, k5]
    refine lt_of_le_of_ne (R _ k2 _ k3).1 fun h0 => ?_
    have := (R _ k2 _ k3).2.mp h0.symm
    rw [← k1, hc] at this; exact absurd this (by decide)
  refine ⟨fun a b e => ?_, fun a b e => ?_⟩
  · simp only [on, Bool.or_eq_true, Bool.and_eq_true] at e
    rcases e with ⟨⟨e1, e2⟩, e3⟩ | ⟨⟨e1, e2⟩, e3⟩
    · rw [dotProduct_comm]; exact kz a b e1 (by simpa [Bool.and_eq_true] using e2) e3
    · exact kz b a e1 (by simpa [Bool.and_eq_true] using e2) e3
  · simp only [off, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at e
    rcases e with ⟨⟨e1, e2⟩, e3⟩ | ⟨⟨e1, e2⟩, e3⟩
    · rw [dotProduct_comm]; exact kp a b e1 (by simpa [Bool.and_eq_true] using e2) e3
    · exact kp b a e1 (by simpa [Bool.and_eq_true] using e2) e3

/-- the objects of the last run -/
def cov (a : Nat) : Bool := (okV a || okF a) && !(decide (a = 72))

theorem covers : ((List.range 75).all fun a => !(cov a) || (List.range 44).any fun i => decide (ob Cc.KN i = a)) = true := by decide +kernel

theorem cov_ob {a : Nat} (h : cov a = true) : ∃ i < 44, ob Cc.KN i = a := by
  have ha : a < 75 := by
    simp only [cov, okV, okF, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h.1 with h | h
    · omega
    · exact h.1.2
  have := List.all_eq_true.mp covers a (List.mem_range.mpr ha)
  rw [h] at this
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, decide_eq_true_eq] at this
  exact this

/-- two realizations: one linear frame change, all objects of the last run proportional -/
theorem prop {X X' : ℕ → E5} (G : Geo X) (G' : Geo X') : ∃ (g g' : E5 ≃ₗ[ℝ] E5) (t : ℕ → ℝ), ∀ a, cov a = true → t a ≠ 0 ∧ pl g' X' a = t a • pl g X a := by
  classical
  obtain ⟨g, x, P, Y, u, Z, e0, e1, e2, e3, I⟩ := normal G
  obtain ⟨g', x', P', Y', u', Z', e0', e1', e2', e3', I'⟩ := normal G'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := El.one_state Z Z' e0 e1 e2 e3 e0' e1' e2' e3'
  have key : ∀ a, ∃ t : ℝ, cov a = true → t ≠ 0 ∧ pl g' X' a = t • pl g X a := by
    intro a
    by_cases h : cov a = true
    · obtain ⟨i, hi, rfl⟩ := cov_ob h
      obtain ⟨s, hs, e⟩ := I i hi
      obtain ⟨s', hs', e'⟩ := I' i hi
      refine ⟨s' / s, fun _ => ⟨div_ne_zero hs' hs, ?_⟩⟩
      rw [e, e', smul_smul, div_mul_cancel₀ _ hs]
    · exact ⟨0, fun h' => absurd h' h⟩
  choose t ht using key
  exact ⟨g, g', t, ht⟩

/-- two vectors that are orthogonal to the same four independent directions -/
theorem prop4 {a1 a2 a3 a4 b1 b2 b3 b4 y y' : E5} {t1 t2 t3 t4 : ℝ} (hi : LinearIndependent ℝ ![a1, a2, a3, a4]) (h1 : t1 ≠ 0 ∧ b1 = t1 • a1) (h2 : t2 ≠ 0 ∧ b2 = t2 • a2)
    (h3 : t3 ≠ 0 ∧ b3 = t3 • a3) (h4 : t4 ≠ 0 ∧ b4 = t4 • a4) (y1 : a1 ⬝ᵥ y = 0) (y2 : a2 ⬝ᵥ y = 0) (y3 : a3 ⬝ᵥ y = 0) (y4 : a4 ⬝ᵥ y = 0)
    (z1 : b1 ⬝ᵥ y' = 0) (z2 : b2 ⬝ᵥ y' = 0) (z3 : b3 ⬝ᵥ y' = 0) (z4 : b4 ⬝ᵥ y' = 0) (hy : y ≠ 0) (hy' : y' ≠ 0) : ∃ t : ℝ, t ≠ 0 ∧ y' = t • y := by
  have k : ∀ {a b : E5} {t : ℝ}, (t ≠ 0 ∧ b = t • a) → b ⬝ᵥ y' = 0 → a ⬝ᵥ y' = 0 := by
    rintro a b t ⟨ht, rfl⟩ hz
    rw [smul_dotProduct, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left ht
  exact Z.meet_planes hi y1 y2 y3 y4 (k h1 z1) (k h2 z2) (k h3 z3) (k h4 z4) hy hy'

theorem com0 : ((List.range 21).all fun v => (List.range 75).any fun f => cov f && off f 0 && off f v) = true := by decide +kernel

/-- the factors of the vertices have one sign -/
theorem signs {X X' : ℕ → E5} (G : Geo X) (G' : Geo X') {g g' : E5 ≃ₗ[ℝ] E5} {t : ℕ → ℝ} (ht : ∀ a, cov a = true → t a ≠ 0 ∧ pl g' X' a = t a • pl g X a) :
    (∀ a b, cov a = true → cov b = true → off a b = true → 0 < t a * t b) ∧ ∀ v < 21, 0 < t 0 * t v := by
  have h1 : ∀ a b, cov a = true → cov b = true → off a b = true → 0 < t a * t b := by
    intro a b ha hb h
    have p := (G.pull g).p a b h
    have p' := (G'.pull g').p a b h
    rw [(ht a ha).2, (ht b hb).2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at p'
    exact Z.pl p' p
  refine ⟨h1, fun v hv => ?_⟩
  obtain ⟨f, _, hf⟩ := List.any_eq_true.mp (List.all_eq_true.mp com0 v (List.mem_range.mpr hv))
  simp only [Bool.and_eq_true] at hf
  obtain ⟨⟨f1, f2⟩, f3⟩ := hf
  have cv : ∀ v < 21, cov v = true := by decide
  exact Z.pp (h1 f 0 f1 (cv 0 (by norm_num)) f2) (h1 f v f1 (cv v hv) f3)

/-- from factors of one sign to a linear map with positive factors -/
theorem finish {nv : Nat} {x x' : ℕ → E5} {g g' : E5 ≃ₗ[ℝ] E5} {t : ℕ → ℝ} (h0 : t 0 ≠ 0) (h : ∀ v < nv, 0 < t 0 * t v ∧ g'.symm (x' v) = t v • g.symm (x v)) :
    ∃ (e : E5 ≃ₗ[ℝ] E5) (c : ℕ → ℝ), ∀ v < nv, 0 < c v ∧ x' v = c v • e (x v) := by
  have k : ∀ v < nv, x' v = t v • g' (g.symm (x v)) := by
    intro v hv
    have := congrArg g' (h v hv).2
    rwa [LinearEquiv.apply_symm_apply, map_smul] at this
  rcases lt_or_gt_of_ne h0 with hn | hp
  · refine ⟨(g.symm.trans g').trans (LinearEquiv.neg ℝ), fun v => -(t v), fun v hv => ⟨?_, ?_⟩⟩
    · have := (h v hv).1
      nlinarith [neg_of_mul_pos_right this hn.le]
    · rw [k v hv]; simp
  · refine ⟨g.symm.trans g', t, fun v hv => ⟨Z.pr (h v hv).1 hp, ?_⟩⟩
    rw [k v hv]; rfl

/-- **Uniqueness of T21** -/
theorem unique21 {x h x' h' : ℕ → E5} (R : Re Tab 21 F21 x h) (R' : Re Tab 21 F21 x' h') : ∃ (e : E5 ≃ₗ[ℝ] E5) (c : ℕ → ℝ), ∀ v < 21, 0 < c v ∧ x' v = c v • e (x v) := by
  have G := geoOf (by decide +kernel) R
  have G' := geoOf (by decide +kernel) R'
  obtain ⟨g, g', t, ht⟩ := prop G G'
  have cv : ∀ v < 21, cov v = true := by decide
  refine finish (g := g) (g' := g') (ht 0 (cv 0 (by norm_num))).1 fun v hv => ⟨(signs G G' ht).2 v hv, ?_⟩
  have := (ht v (cv v hv)).2
  simpa only [pl, jn, show v < 50 by omega, ite_true] using this

theorem Re.z {T : List (List Nat)} {nv : Nat} {fs : List Nat} {x h : ℕ → E5} (R : Re T nv fs x h) (f v : Nat) (hf : f ∈ fs) (hv : v < nv) (i : (T.getD f []).contains v = true) : h f ⬝ᵥ x v = 0 :=
  (R f hf v hv).2.mpr i

theorem Re.p {T : List (List Nat)} {nv : Nat} {fs : List Nat} {x h : ℕ → E5} (R : Re T nv fs x h) (f v : Nat) (hf : f ∈ fs) (hv : v < nv) (i : (T.getD f []).contains v = false) : 0 < h f ⬝ᵥ x v :=
  lt_of_le_of_ne (R f hf v hv).1 fun h0 => by
    have := (R f hf v hv).2.mp h0.symm
    rw [i] at this; exact absurd this (by decide)

/-- the pulled objects keep the products -/
theorem pd (g : E5 ≃ₗ[ℝ] E5) (f v : E5) : Z.pull g f ⬝ᵥ g.symm v = f ⬝ᵥ v := by rw [← Z.pull_dot, LinearEquiv.apply_symm_apply]

/-- **Uniqueness of T22** -/
theorem unique22 {x h x' h' : ℕ → E5} (R : Re Tab22 22 F22 x h) (R' : Re Tab22 22 F22 x' h') : ∃ (e : E5 ≃ₗ[ℝ] E5) (c : ℕ → ℝ), ∀ v < 22, 0 < c v ∧ x' v = c v • e (x v) := by
  have G := geoOf (by decide +kernel) R
  have G' := geoOf (by decide +kernel) R'
  obtain ⟨g, g', t, ht⟩ := prop G G'
  obtain ⟨s1, s2⟩ := signs G G' ht
  have cv : ∀ v < 21, cov v = true := by decide
  have hv : ∀ v < 21, t v ≠ 0 ∧ g'.symm (x' v) = t v • g.symm (x v) := by
    intro v hv
    have := ht v (cv v hv)
    simpa only [pl, jn, show v < 50 by omega, ite_true] using this
  have hf : ∀ f, cov (50 + f) = true → t (50 + f) ≠ 0 ∧ Z.pull g' (h' f) = t (50 + f) • Z.pull g (h f) := by
    intro f hf
    have := ht _ hf
    simpa only [pl, jn, show ¬ 50 + f < 50 by omega, ite_false, Nat.add_sub_cancel_left] using this
  have q : ∀ (g : E5 ≃ₗ[ℝ] E5) (f v : E5), g.symm v ⬝ᵥ Z.pull g f = f ⬝ᵥ v := fun g f v => by rw [dotProduct_comm, pd]
  -- the form 22
  have i1 : LinearIndependent ℝ ![g.symm (x 4), g.symm (x 10), g.symm (x 18), g.symm (x 20)] := by
    refine Z.li4 (p := Z.pull g (h 23)) (q := Z.pull g (h 24)) (r := Z.pull g (h 16)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Z.ne_of_dot (f := Z.pull g (h 0)) ?_)
    · rw [pd]; exact (R.p _ _ (by decide) (by decide) rfl).ne'
    · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact (R.p _ _ (by decide) (by decide) rfl).ne'
    · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact (R.p _ _ (by decide) (by decide) rfl).ne'
    · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R.p _ _ (by decide) (by decide) rfl
  have n22 : ∀ {x h : ℕ → E5}, Re Tab22 22 F22 x h → ∀ g : E5 ≃ₗ[ℝ] E5, Z.pull g (h 22) ≠ 0 := fun R g => Z.pull_ne (Z.ne_of_dot' (R.p 22 0 (by decide) (by decide) rfl))
  obtain ⟨t22, h22⟩ : ∃ t : ℝ, t ≠ 0 ∧ Z.pull g' (h' 22) = t • Z.pull g (h 22) := by
    refine prop4 i1 (hv _ (by norm_num)) (hv _ (by norm_num)) (hv _ (by norm_num)) (hv _ (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (n22 R g) (n22 R' g')
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact R'.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact R'.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact R'.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact R'.z _ _ (by decide) (by decide) rfl
  -- the vertex 21
  have cf : ∀ f, f < 25 → f ≠ 21 → f ≠ 22 → cov (50 + f) = true := by decide
  have hf' : ∀ f ∈ [14, 18, 22, 24], ∃ t : ℝ, t ≠ 0 ∧ Z.pull g' (h' f) = t • Z.pull g (h f) := by
    intro f hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨_, hf 14 (cf _ (by norm_num) (by norm_num) (by norm_num))⟩
    · exact ⟨_, hf 18 (cf _ (by norm_num) (by norm_num) (by norm_num))⟩
    · exact ⟨_, h22⟩
    · exact ⟨_, hf 24 (cf _ (by norm_num) (by norm_num) (by norm_num))⟩
  have i2 : LinearIndependent ℝ ![Z.pull g (h 14), Z.pull g (h 18), Z.pull g (h 22), Z.pull g (h 24)] := by
    refine Z.li4 (p := g.symm (x 20)) (q := g.symm (x 18)) (r := g.symm (x 6)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Z.ne_of_dot' (x := g.symm (x 0)) ?_)
    · rw [q]; exact (R.p _ _ (by decide) (by decide) rfl).ne'
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact (R.p _ _ (by decide) (by decide) rfl).ne'
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [q]; exact (R.p _ _ (by decide) (by decide) rfl).ne'
    · rw [q]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R.p _ _ (by decide) (by decide) rfl
  have n21 : ∀ {x h : ℕ → E5}, Re Tab22 22 F22 x h → ∀ g : E5 ≃ₗ[ℝ] E5, g.symm (x 21) ≠ 0 := by
    intro x h R g h0
    have := R.p 0 21 (by decide) (by decide) rfl
    rw [← pd g, h0, dotProduct_zero] at this; exact lt_irrefl _ this
  obtain ⟨t21, n, e21⟩ : ∃ t : ℝ, t ≠ 0 ∧ g'.symm (x' 21) = t • g.symm (x 21) := by
    obtain ⟨_, k1⟩ := hf' 14 (by decide)
    obtain ⟨_, k2⟩ := hf' 18 (by decide)
    obtain ⟨_, k3⟩ := hf' 22 (by decide)
    obtain ⟨_, k4⟩ := hf' 24 (by decide)
    refine prop4 i2 k1 k2 k3 k4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (n21 R g) (n21 R' g')
    · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R'.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R'.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R'.z _ _ (by decide) (by decide) rfl
    · rw [pd]; exact R'.z _ _ (by decide) (by decide) rfl
  -- its sign, by the facet 10
  have s21 : 0 < t 0 * t21 := by
    have a1 := R.p 10 21 (by decide) (by decide) rfl
    have a2 := R'.p 10 21 (by decide) (by decide) rfl
    have c10 := cf 10 (by norm_num) (by norm_num) (by norm_num)
    rw [← pd g', (hf 10 c10).2, e21, smul_dotProduct, dotProduct_smul, pd, smul_eq_mul, smul_eq_mul, ← mul_assoc] at a2
    have a3 := Z.pl a2 a1
    exact Z.pp (s1 60 0 c10 (cv 0 (by norm_num)) rfl) a3
  refine finish (g := g) (g' := g') (t := fun v => if v = 21 then t21 else t v) ?_ fun v h1 => ?_
  · simpa using (hv 0 (by norm_num)).1
  · by_cases h2 : v = 21
    · subst h2; simpa using ⟨s21, e21⟩
    · simp only [h2, ite_false, show (0 : ℕ) ≠ 21 by norm_num]
      exact ⟨s2 v (by omega), (hv v (by omega)).2⟩

/-! ## The words of PU6U -/
/-- five independent points -/
theorem indep5 {X : ℕ → E5} (G : Geo X) : LinearIndependent ℝ ![X 14, X 0, X 3, X 7, X 1] := by
  refine Z.tri _ ![X 50, X 53, X 60, X 56, X 51] (fun i => ?_) (fun i j hij => ?_)
  · fin_cases i
    · exact (G.p 50 14 rfl).ne'
    · exact (G.p 53 0 rfl).ne'
    · exact (G.p 60 3 rfl).ne'
    · exact (G.p 56 7 rfl).ne'
    · exact (G.p 51 1 rfl).ne'
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact G.z 50 _ rfl
      | exact G.z 53 _ rfl
      | exact G.z 60 _ rfl
      | exact G.z 56 _ rfl

/-- each vertex is off a facet, and two vertices are separated by a facet -/
def sepOk (T : List (List Nat)) (nv : Nat) (fs : List Nat) : Bool :=
  ((List.range nv).all fun v => fs.any fun f => !(T.getD f []).contains v) &&
    (List.range nv).all fun v => (List.range nv).all fun w => decide (v = w) || fs.any fun f => (T.getD f []).contains v && !(T.getD f []).contains w

section

variable {T : List (List Nat)} {nv : Nat} {fs : List Nat} {x h : ℕ → E5}

theorem span_top (G : Geo (jn x h)) (hn : 21 ≤ nv) : Submodule.span ℝ (Set.range fun v : Fin nv => x v) = ⊤ := by
  have hli := indep5 G
  have ht := hli.span_eq_top_of_card_eq_finrank (by simp)
  refine top_le_iff.mp (ht ▸ Submodule.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  have g : ∀ v, v < 21 → jn x h v ∈ Set.range fun v : Fin nv => x v := by
    intro v hv
    exact ⟨⟨v, by omega⟩, by simp only [jn, show v < 50 by omega, ite_true]⟩
  fin_cases i
  · exact g 14 (by norm_num)
  · exact g 0 (by norm_num)
  · exact g 3 (by norm_num)
  · exact g 7 (by norm_num)
  · exact g 1 (by norm_num)

theorem hpoly (hr : redOk T nv fs = true) (hs : sepOk T nv fs = true) (R : Re T nv fs x h) : PU6.HPoly fun v : Fin nv => x v := by
  classical
  have hn : 21 ≤ nv := by simp only [redOk, Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.1
  simp only [sepOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
  obtain ⟨hs1, hs2⟩ := hs
  refine ⟨span_top (geoOf hr R) hn, ⟨∑ f ∈ fs.toFinset, HubN.dl (h f), fun v => ?_⟩,
    fun v => ⟨∑ f ∈ fs.toFinset.filter (fun f => (T.getD f []).contains (v : ℕ) = true), HubN.dl (h f), ?_, fun w hw => ?_⟩⟩
  · obtain ⟨f, h1, h2⟩ := hs1 v v.2
    rw [LinearMap.sum_apply]
    refine Finset.sum_pos' (fun f hf => by rw [HubN.dl_apply]; exact (R f (List.mem_toFinset.mp hf) v v.2).1) ⟨f, List.mem_toFinset.mpr h1, ?_⟩
    rw [HubN.dl_apply]; exact R.p f v h1 v.2 h2
  · rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun f hf => ?_
    rw [Finset.mem_filter] at hf
    rw [HubN.dl_apply]; exact R.z f v (List.mem_toFinset.mp hf.1) v.2 hf.2
  · obtain ⟨f, h1, h2, h3⟩ := (hs2 v v.2 w w.2).resolve_left (fun e => hw (Fin.ext e).symm)
    rw [LinearMap.sum_apply]
    refine Finset.sum_pos' (fun f hf => by rw [HubN.dl_apply]; exact (R f (List.mem_toFinset.mp (Finset.mem_filter.mp hf).1) w w.2).1)
      ⟨f, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h1, h2⟩, ?_⟩
    rw [HubN.dl_apply]; exact R.p f w h1 w.2 h3

theorem hpu (hU : ∀ {x h x' h' : ℕ → E5}, Re T nv fs x h → Re T nv fs x' h' → ∃ (e : E5 ≃ₗ[ℝ] E5) (c : ℕ → ℝ), ∀ v < nv, 0 < c v ∧ x' v = c v • e (x v))
    (R : Re T nv fs x h) : PU6.HPU fun v : Fin nv => x v := by
  classical
  intro E' _ _ _ hd x' hF
  let e : E' ≃ₗ[ℝ] E5 := LinearEquiv.ofFinrankEq _ _ hd
  have key : ∀ f, ∃ u : E5, f ∈ fs → ∀ v : Fin nv, 0 ≤ u ⬝ᵥ e (x' v) ∧ (u ⬝ᵥ e (x' v) = 0 ↔ (T.getD f []).contains (v : ℕ) = true) := by
    intro f
    by_cases hf : f ∈ fs
    · obtain ⟨H', h'⟩ := hF (HubN.dl (h f)) (fun v => by rw [HubN.dl_apply]; exact (R f hf v v.2).1)
      refine ⟨fun i => H' (e.symm (fun j => if i = j then 1 else 0)), fun _ v => ?_⟩
      have h1 := LinearMap.pi_apply_eq_sum_univ (H'.comp e.symm.toLinearMap) (e (x' v))
      have h2 : (fun i => H' (e.symm (fun j => if i = j then 1 else 0))) ⬝ᵥ e (x' v) = H' (x' v) := by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, smul_eq_mul] at h1
        rw [h1]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h2]
      refine ⟨(h' v).1, (h' v).2.trans ?_⟩
      rw [HubN.dl_apply]; exact (R f hf v v.2).2
    · exact ⟨0, fun h0 => absurd h0 hf⟩
  choose h' hh using key
  have R' : Re T nv fs (fun v => if hv : v < nv then e (x' ⟨v, hv⟩) else 0) h' := by
    intro f hf v hv
    simp only [hv, dite_true]
    exact hh f hf ⟨v, hv⟩
  obtain ⟨g, c, hc⟩ := hU R R'
  refine ⟨g.trans e.symm, fun v => c v, fun v => ⟨(hc v v.2).1, ?_⟩⟩
  have h1 := (hc v v.2).2
  simp only [v.2, dite_true] at h1
  have h2 := congrArg e.symm h1
  simpa using h2

end

/-- homogeneous polytopes with 21 + i vertices, i = 0, 1 -/
theorem homog2 (v : ℕ) (h1 : 21 ≤ v) (h2 : v ≤ 22) : ∃ x : Fin v → E5, PU6.HPoly x ∧ PU6.HPU x := by
  obtain rfl | rfl : v = 21 ∨ v = 22 := by omega
  · obtain ⟨x, h, R⟩ := Md.model21
    exact ⟨_, hpoly (by decide +kernel) (by decide +kernel) R, hpu unique21 R⟩
  · obtain ⟨x, h, R⟩ := Md.model22
    exact ⟨_, hpoly (by decide +kernel) (by decide +kernel) R, hpu unique22 R⟩

theorem homog_all (r v : ℕ) (h1 : 21 ≤ v) (h2 : v ≤ 22) : ∃ (ι E : Type) (_ : Fintype ι) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : FiniteDimensional ℝ E)
    (x : ι → E), Fintype.card ι = v + r ∧ finrank ℝ E = 4 + r + 1 ∧ PU6.HPoly x ∧ PU6.HPU x := by
  induction r with
  | zero =>
    obtain ⟨x, k1, k2⟩ := homog2 v h1 h2
    exact ⟨Fin v, E5, inferInstance, inferInstance, inferInstance, inferInstance, x, by simp, by simp, k1, k2⟩
  | succ r ih =>
    obtain ⟨ι, E, i1, i2, i3, i4, x, k1, k2, k3, k4⟩ := ih
    refine ⟨Option ι, E × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, PU6.pyr x, ?_, ?_, PU6.HPoly_pyr x k3, PU6.HPU_pyr x k4⟩
    · rw [Fintype.card_option, k1]; ring
    · rw [Module.finrank_prod, Module.finrank_self, k2]; ring

/-- **Every dimension d >= 4 and every vertex number v >= d + 17**: a projectively unique d-polytope with exactly v vertices. -/
theorem every_vertex_number_all_dim (d : ℕ) (hd : 4 ≤ d) (v : ℕ) (hv : d + 17 ≤ v) : ∃ p : Fin v → Fin d → ℝ, PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p := by
  rcases Nat.lt_or_ge v (d + 19) with h | h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨ι, E, i1, i2, i3, i4, x, h1, h2, h3, h4⟩ := homog_all r (v - r) (by omega) (by omega)
    let s : Fin v ≃ ι := (finCongr (by rw [h1]; omega)).trans (Fintype.equivFin ι).symm
    exact PU6.affine_of_homog h2 (x ∘ s) (PU6.HPoly_equiv x s h3) (PU6.HPU_equiv x s h4)
  · exact HubS.every_vertex_number_all_dim d hd v h

end T21

end PT4
