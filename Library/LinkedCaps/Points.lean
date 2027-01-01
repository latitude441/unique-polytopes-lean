/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LinkedCaps.Defs
public import Library.DimSix.Main
public import Library.Caps.Kernel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. n >= 7 is an integer, th = 2 pi/n, c = cos(th), and for a residue t modulo n the angle ang(t) is val(t)*th with val(t) in {0, ..., n-1}. a_t is the unit vector with the angle ang(t). v_t is the point with the angle ang(t) + th/2 and the length 1/cos(th/2). A cell is a pair (s_1, s_2) of residues. The points of R^4 = R^2 x R^2 are (v_i, 0), (0, v_j) and the caps (capPt)
D(s) = (v_(s_1), 2 a_(s_2))/(1+2c), D'(s) = (2 a_(s_1), v_(s_2))/(1+2c), X(s) = (a_(s_1), (1+2c) a_(s_2))/(2c(1+c)), X'(s) = ((1+2c) a_(s_1), a_(s_2))/(2c(1+c)), O(s) = (a_(s_1), a_(s_2))/(1+c).
These are the points of Section 3 of the paper on projectively unique polytopes. The model vectors (vx, cap) of R^5 were defined in another file with trigonometric coefficients and have the height as the last coordinate.

v_spec. The scalar product of a_t and v_t is cos(th/2)/cos(th/2) = 1, because the angles differ by th/2. The angle of a_(t+1) is ang(t) + th modulo 2 pi, so the difference is th/2 again. For n >= 7, cos(th/2) > 0.
Th, Th_eq. Th is the linear bijection (h, y) -> (y_0, y_1, y_2, y_3, h) from R x R^4 to R^5. So a vector w with w_k = h y_k for k < 4 and w_4 = h is h Th(1, y).
Qq. The coefficients Q = cos(th/2) - cos(3 th/2) and q of the model are 2(1-c) cos(th/2) and (1-c)(1+2c). These are the addition formulas and cos(2 th) = 2c^2 - 1.
cap_pt. With p = 1 - c > 0, each model cap is h Th(1, cap point), with the factor h = p cos(th/2)(1+2c) for D and D', h = 2pc(1+c) for X and X', and h = 1 + c for O. All these are positive for n >= 7. The proof compares the five coordinates, with Qq.
vx_pt. The model vector of a polygon vertex is cos(th/2) Th(1, point). For the caps use cap_pt.

of_homog. Let x_i = l_i Theta(1, v_i) with l_i > 0 and a linear bijection Theta from R x R^d to E, and let x be a homogeneous polytope that is projectively unique in the homogeneous sense.
Affine span: Theta(1, p) is a combination of the x_i. So (1, p) is a combination of the (1, v_i); the first coordinate shows that the coefficients have the sum 1, and p is in the affine span.
Convex position: let v_i be in the convex hull of points v_j with j in s, and suppose that i is not in s. The form H with H(x_i) = 0 and H(x_j) > 0 for the other j gives the function p -> H(Theta(1, p)), which is positive on the v_j with j in s, hence on their convex hull, so at v_i. This is a contradiction.
Projective uniqueness: let w be a polytope and s an isomorphism of the face lattices. A form H >= 0 on the x_i gives a face of v, namely the set where H(x_i) = 0. Its image under s is a face of w, given by an affine function, that is, by a form H' on R x R^d with H'(1, w_(s(i))) >= 0 and the same zeros. So the hypothesis of homogeneous projective uniqueness holds for the vectors (1, w_(s(i))), and there are a linear bijection g and k_i > 0 with (1, w_(s(i))) = k_i g(x_i) = k_i l_i g(Theta(1, v_i)). So the linear bijection g Theta carries (1, v_i) to a positive multiple of (1, w_(s(i))).

The other results of the file.
The points of R^4 of the paper text, and the step from the homogeneous form to these explicit points.
Write th = 2 pi/n, c = cos th. The vector VE i of the model is cos(th/2) (v_i, 0, 1) and UE j is cos(th/2) (0, v_j, 1). For the caps use Q = cos(th/2) - cos(3 th/2) = 2 (1-c) cos(th/2) and q = c - cos 2th = (1-c)(1+2c): the vector of D(i,j) is p VE i + Q UC j = (1-c) cos(th/2) (v_i, 2 a_j, 1+2c), that of X(i,j) is p VC i + q UC j = (1-c) (a_i, (1+2c) a_j, 2c(1+c)), that of O(i,j) is (a_i, a_j, 1+c); D', X' by exchange. So each model vector is its (positive) height times (point of the text, 1) (`vx_pt`). `of_homog`: let x i = h i * Th(1, v i), h i > 0, Th a linear isomorphism. The affine span and the convex position of the v i follow from the span and the exposed rays of the x i; an isomorphism of the face lattices gives for each form H >= 0 at the x i a form with the same zeros at the vertices of the other polytope, so homogeneous uniqueness gives the linear map.

Notes on the statements. `a`, `v`, `capPt`, `pt` are the formulas of the text, with c = cos (2 pi/n); `v_spec` is the condition a_t . v_t = a_(t+1) . v_t = 1 by which the text defines v_t. PU6.IsPolytope: the listed points span R^4 affinely and are in convex position (so they are different and are the vertices of their hull).

=== STATEMENTS
* v_spec : Let n >= 7 and let t be a residue modulo n. Then a_t . v_t = 1 and a_(t+1) . v_t = 1, where a_t = (cos(ang t), sin(ang t)), v_t = (cos(ang t + th/2), sin(ang t + th/2))/cos(th/2), th = 2 pi/n and ang(t) = val(t) th.
  Reader verdict: FAITHFUL
* Th_eq : Let h be a real number, y a vector of R^4 and w a vector of R^5 with w_k = h y_k for k = 0, 1, 2, 3 and w_4 = h. Then w = h Th(1, y), where Th(r, y) = (y_0, y_1, y_2, y_3, r).
  Reader verdict: FAITHFUL
* cap_pt : Let n >= 7. For each of the five kinds k of caps (D, D', X, X', O) and each cell s there is a real number h > 0 such that the model vector cap(k, s) of R^5 is h Th(1, capPt(k, s)), where capPt(k, s) is the point of R^4 given by the formulas in the hand proof.
  Reader verdict: FAITHFUL
* vx_pt : Let n >= 7, and let z be a family of cells with any type of labels. For each vertex label b (a vertex of the first or of the second n-gon, or a cap of the six forced families, or a cap O at a cell of z) there is a real number h > 0 such that the model vector vx(z, b) of R^5 is h Th(1, pt(z, b)), where pt(z, b) is the corresponding point of R^4.
  Reader verdict: FAITHFUL
* of_homog : Let I be a finite type, E a finite-dimensional real vector space, d a natural number and Theta a linear bijection from R x R^d to E. Let x be a family of vectors of E, v a family of points of R^d and l a family of real numbers, all with the labels I, with l_i > 0 and x_i = l_i Theta(1, v_i) for all i. Suppose that x is a homogeneous polytope (HPoly: the x_i span E, some linear form is positive at all x_i, and for each i some linear form is 0 at x_i and positive at all other x_j) and projectively unique in the homogeneous sense (HPU). Then v is a polytope (it spans R^d affinely and is convexly independent), and v is projectively unique: every isomorphism of its face lattice with that of a polytope w with finitely many vertices is induced by a linear bijection of R x R^d that carries each (1, v_i) to a positive multiple of (1, w_(s(i))).
  Reader verdict: FAITHFUL
* a, v, capPt, pt : The points (2), (3) of the text in R^4: v_t, the polygon vertices (v_i, 0) and (0, v_j), and the five kinds of caps, with c = cos(2 pi/n). For n >= 7: a_t . v_t = a_(t+1) . v_t = 1, and each vector of the model is a positive multiple of (point, 1). For every homogeneous polytope that is homogeneously unique: points v_i with x_i = l_i (1, v_i), l_i > 0, are the vertices of a projectively unique polytope.
* Qq : Q = 2 (1-c) cos(th/2) and q = (1-c)(1+2c)
-/

/-! # Linked caps: points

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module

namespace PT4.Lnk

open PT4.Cap

section

variable {n : ℕ} {κ : Type}

/-- the unit vector a_t = (cos t th, sin t th), th = 2 pi / n -/
noncomputable def a (t : ZMod n) : Fin 2 → ℝ := ![Real.cos (ang t), Real.sin (ang t)]
/-- the vertex v_t of the regular n-gon {y : a_t . y <= 1 for all t}; see `v_spec` -/
noncomputable def v (t : ZMod n) : Fin 2 → ℝ := ![Real.cos (ang t + th n / 2) / Real.cos (th n / 2), Real.sin (ang t + th n / 2) / Real.cos (th n / 2)]
/-- a point (y,z) of R^4 = R^2 x R^2 -/
def pr (y z : Fin 2 → ℝ) : Fin 4 → ℝ := ![y 0, y 1, z 0, z 1]

/-- the caps, formulas (2) and (3) of the text, c = cos th -/
noncomputable def capPt : Kind → Cl n → Fin 4 → ℝ
  | .D, s => (1 / (1 + 2 * Real.cos (th n))) • pr (v s.1) ((2 : ℝ) • a s.2)
  | .D', s => (1 / (1 + 2 * Real.cos (th n))) • pr ((2 : ℝ) • a s.1) (v s.2)
  | .X, s => (1 / (2 * Real.cos (th n) * (1 + Real.cos (th n)))) • pr (a s.1) ((1 + 2 * Real.cos (th n)) • a s.2)
  | .X', s => (1 / (2 * Real.cos (th n) * (1 + Real.cos (th n)))) • pr ((1 + 2 * Real.cos (th n)) • a s.1) (a s.2)
  | .O, s => (1 / (1 + Real.cos (th n))) • pr (a s.1) (a s.2)

/-- the vertices: v_i = (v_i, 0), u_j = (0, v_j) and the caps -/
noncomputable def pt (z : κ → Cl n) : Vx n κ → Fin 4 → ℝ
  | .inl (.inl i) => pr (v i) 0
  | .inl (.inr j) => pr 0 (v j)
  | .inr c => capPt (kd c) (ce z c)

/-- the definition of v_t in the text: a_t . v_t = a_(t+1) . v_t = 1 -/
theorem v_spec [NeZero n] (hn : 7 ≤ n) (t : ZMod n) : a t ⬝ᵥ v t = 1 ∧ a (t + 1) ⬝ᵥ v t = 1 := by
  have hC2 := (level_pos hn).2.2.2.2.ne'
  have k1 := Ker.cos_add' t 1
  have k2 := Ker.sin_add' t 1
  rw [Int.cast_one] at k1 k2
  have e : ∀ x y s t c : ℝ, x * (y / c) + s * (t / c) = (x * y + s * t) / c := fun x y s t c => by ring
  constructor
  · simp only [a, v, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h : Real.cos (th n / 2) = Real.cos (ang t) * Real.cos (ang t + th n / 2) + Real.sin (ang t) * Real.sin (ang t + th n / 2) := by
      rw [← Real.cos_sub, ← Real.cos_neg]; congr 1; ring
    rw [e, ← h, div_self hC2]
  · simp only [a, v, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [k1, k2]
    have h : Real.cos (th n / 2) = Real.cos (ang t + ((1 : ℤ) : ℝ) * th n) * Real.cos (ang t + th n / 2) + Real.sin (ang t + ((1 : ℤ) : ℝ) * th n) * Real.sin (ang t + th n / 2) := by
      rw [← Real.cos_sub]; congr 1; push_cast; ring
    rw [e, ← h, div_self hC2]

/-! ## 2. The model vectors are positive multiples of (point, 1) -/

/-- (t, y) in R x R^4 as a vector of R^5, the height at the end -/
def Th : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] E5 where
  toFun p := ![p.2 0, p.2 1, p.2 2, p.2 3, p.1]
  invFun x := (x 4, ![x 0, x 1, x 2, x 3])
  map_add' p q := by funext k; fin_cases k <;> simp
  map_smul' r p := by funext k; fin_cases k <;> simp
  left_inv p := by
    refine Prod.ext rfl (funext fun k => ?_)
    fin_cases k <;> simp
  right_inv x := by funext k; fin_cases k <;> simp

theorem Th_eq (h : ℝ) (y : Fin 4 → ℝ) (w : E5) (h0 : w 0 = h * y 0) (h1 : w 1 = h * y 1) (h2 : w 2 = h * y 2) (h3 : w 3 = h * y 3) (h4 : w 4 = h) : w = h • Th (1, y) := by
  funext k
  fin_cases k
  · simpa [Th] using h0
  · simpa [Th] using h1
  · simpa [Th] using h2
  · simpa [Th] using h3
  · simpa [Th] using h4

/-- Q = 2 (1-c) cos(th/2) and q = (1-c)(1+2c) -/
theorem Qq : Q n = 2 * p n * Real.cos (th n / 2) ∧ q n = p n * (1 + 2 * Real.cos (th n)) := by
  have e1 : (3 : ℝ) * th n / 2 = th n + th n / 2 := by ring
  have e2 : Real.cos (th n) = 2 * Real.cos (th n / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
  have e3 : Real.sin (th n) = 2 * Real.sin (th n / 2) * Real.cos (th n / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
  have e4 := Real.sin_sq_add_cos_sq (th n / 2)
  constructor
  · unfold Q p
    rw [e1, Real.cos_add, e3]
    have e5 : Real.sin (th n / 2) ^ 2 = 1 - Real.cos (th n / 2) ^ 2 := by linarith
    have e6 : Real.cos (th n / 2) - (Real.cos (th n) * Real.cos (th n / 2) - 2 * Real.sin (th n / 2) * Real.cos (th n / 2) * Real.sin (th n / 2))
        = Real.cos (th n / 2) * (1 - Real.cos (th n) + 2 * Real.sin (th n / 2) ^ 2) := by ring
    rw [e6, e5, e2]; ring
  · unfold q p
    rw [Real.cos_two_mul]; ring

theorem cap_pt [NeZero n] (hn : 7 ≤ n) (k : Kind) (s : Cl n) : ∃ h : ℝ, 0 < h ∧ cap k s = h • Th (1, capPt k s) := by
  obtain ⟨hp, hpq, hQ, hC, hC2⟩ := level_pos hn
  obtain ⟨eQ, eq⟩ := Qq (n := n)
  have k1 : 0 < 1 + 2 * Real.cos (th n) := by linarith
  have k2 : 0 < 1 + Real.cos (th n) := by linarith
  have ep : p n = 1 - Real.cos (th n) := rfl
  cases k with
  | D =>
    refine ⟨p n * Real.cos (th n / 2) * (1 + 2 * Real.cos (th n)), by positivity, Th_eq _ _ _ ?_ ?_ ?_ ?_ ?_⟩ <;> simp [cap, VE, UC, capPt, pr, a, v, eQ] <;> field_simp
  | D' =>
    refine ⟨p n * Real.cos (th n / 2) * (1 + 2 * Real.cos (th n)), by positivity, Th_eq _ _ _ ?_ ?_ ?_ ?_ ?_⟩ <;> simp [cap, VC, UE, capPt, pr, a, v, eQ] <;> field_simp; ring
  | X =>
    refine ⟨p n * (2 * Real.cos (th n) * (1 + Real.cos (th n))), by positivity, Th_eq _ _ _ ?_ ?_ ?_ ?_ ?_⟩ <;> simp [cap, VC, UC, capPt, pr, a, eq] <;> field_simp; ring
  | X' =>
    refine ⟨p n * (2 * Real.cos (th n) * (1 + Real.cos (th n))), by positivity, Th_eq _ _ _ ?_ ?_ ?_ ?_ ?_⟩ <;> simp [cap, VC, UC, capPt, pr, a, eq] <;> field_simp; ring
  | O =>
    refine ⟨1 + Real.cos (th n), by positivity, Th_eq _ _ _ ?_ ?_ ?_ ?_ ?_⟩ <;> simp [cap, VC, UC, ctr, capPt, pr, a, ep] <;> field_simp; ring

/-- each vector of the model is a positive multiple of (point of the text, 1) -/
theorem vx_pt [NeZero n] (hn : 7 ≤ n) (z : κ → Cl n) (b : Vx n κ) : ∃ h : ℝ, 0 < h ∧ vx z b = h • Th (1, pt z b) := by
  have hC2 := (level_pos hn).2.2.2.2
  rcases b with (i | j) | c
  · refine ⟨Real.cos (th n / 2), hC2, Th_eq _ _ _ ?_ ?_ ?_ ?_ ?_⟩ <;> simp [vx, VE, pt, pr, v] <;> field_simp
  · refine ⟨Real.cos (th n / 2), hC2, Th_eq _ _ _ ?_ ?_ ?_ ?_ ?_⟩ <;> simp [vx, UE, pt, pr, v] <;> field_simp
  · exact cap_pt hn _ _

end

/-! ## 3. From the homogeneous form to given points -/

/-- PU6.affine_of_homog for given points v with x i = h i * Th (1, v i), h i > 0 -/
theorem of_homog {ι : Type} [Fintype ι] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {d : ℕ} (Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E)
    (x : ι → E) (v : ι → Fin d → ℝ) (l : ι → ℝ) (hl : ∀ i, 0 < l i) (hxv : ∀ i, x i = l i • Θ (1, v i)) (hx : PU6.HPoly x) (hu : PU6.HPU x) :
    PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v := by
  obtain ⟨hspan, _, hvert⟩ := hx
  have hfr : finrank ℝ (ℝ × (Fin d → ℝ)) = finrank ℝ E := Θ.finrank_eq
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- affine span
    rw [eq_top_iff]
    intro p _
    have hp : Θ (1, p) ∈ Submodule.span ℝ (Set.range x) := by rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hp
    obtain ⟨m, hm⟩ := hp
    have h1 : ((1, p) : ℝ × (Fin d → ℝ)) = ∑ i, (m i * l i) • ((1, v i) : ℝ × (Fin d → ℝ)) := by
      apply Θ.injective
      rw [← hm, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      nth_rewrite 1 [hxv i]
      rw [map_smul, smul_smul]
    have h2 : ∑ i, m i * l i = 1 := by
      have := congrArg Prod.fst h1
      rw [Prod.fst_sum] at this
      simpa using this.symm
    have h3 : p = ∑ i, (m i * l i) • v i := by
      have := congrArg Prod.snd h1
      rw [Prod.snd_sum] at this
      simpa using this
    rw [h3, ← Finset.affineCombination_eq_linear_combination _ _ _ h2]
    exact affineCombination_mem_affineSpan h2 v
  · -- convex position
    intro s i hi
    by_contra his
    obtain ⟨H, h1, h2⟩ := hvert i
    have hconv : Convex ℝ {p : Fin d → ℝ | 0 < H (Θ (1, p))} := by
      intro p hp q hq a b ha hb hab
      show 0 < H (Θ (1, a • p + b • q))
      have e : ((1, a • p + b • q) : ℝ × (Fin d → ℝ)) = a • (1, p) + b • (1, q) := by
        apply Prod.ext
        · simp [hab]
        · rfl
      rw [e, map_add, map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hp' : 0 < H (Θ (1, p)) := hp
      have hq' : 0 < H (Θ (1, q)) := hq
      rcases ha.lt_or_eq with h | h
      · have := mul_pos h hp'; have := mul_nonneg hb hq'.le; linarith
      · have hb1 : b = 1 := by linarith
        rw [← h, hb1]; linarith
    have hval : ∀ j, H (x j) = l j * H (Θ (1, v j)) := fun j => by
      nth_rewrite 1 [hxv j]; rw [map_smul, smul_eq_mul]
    have hsub : v '' s ⊆ {p : Fin d → ℝ | 0 < H (Θ (1, p))} := by
      rintro _ ⟨j, hj, rfl⟩
      have hji : j ≠ i := fun h => his (h ▸ hj)
      have := h2 j hji
      rw [hval j] at this
      exact (pos_iff_pos_of_mul_pos this).1 (hl j)
    have h3 : 0 < H (Θ (1, v i)) := convexHull_min hsub hconv hi
    have h4 := mul_pos (hl i) h3
    rw [← hval i, h1] at h4
    exact lt_irrefl _ h4
  · -- projective uniqueness
    intro κ _ w hw σ hσ
    have hfr' : finrank ℝ (ℝ × (Fin d → ℝ)) = finrank ℝ E := hfr
    obtain ⟨g, k, hg⟩ := hu (ℝ × (Fin d → ℝ)) hfr' (fun i => (1, w (σ i))) (by
      intro H hH
      have hval : ∀ i, H (x i) = l i * (H (Θ (1, 0)) + ∑ k, H (Θ (0, Pi.single k 1)) * v i k) := by
        intro i
        nth_rewrite 1 [hxv i]
        rw [map_smul, smul_eq_mul]
        have := PU6.dual_coord (H.comp Θ.toLinearMap) 1 (v i)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, one_mul] at this
        rw [this]
      have hz : ∀ i, H (x i) = 0 ↔ H (Θ (1, 0)) + ∑ k, H (Θ (0, Pi.single k 1)) * v i k = 0 := fun i => by
        rw [hval i]; simp [(hl i).ne']
      have hface : PU6.IsFace v {i | H (x i) = 0} := by
        refine ⟨H (Θ (1, 0)), fun k => H (Θ (0, Pi.single k 1)), fun i => ?_, ?_⟩
        · have h1 := hH i
          rw [hval i] at h1
          exact nonneg_of_mul_nonneg_right h1 (hl i)
        · ext i; exact hz i
      obtain ⟨b, a, h1, h2⟩ := (hσ _).1 hface
      let H' : Dual ℝ (ℝ × (Fin d → ℝ)) :=
        { toFun := fun p => b * p.1 + ∑ k, a k * p.2 k
          map_add' := by intro p q; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
          map_smul' := by
            intro t p
            simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
            congr 1
            · ring
            · apply Finset.sum_congr rfl; intro k _; ring }
      have hH' : ∀ i, H' (1, w (σ i)) = b + ∑ k, a k * w (σ i) k := fun i => by
        show b * 1 + _ = _; rw [mul_one]
      refine ⟨H', fun i => ⟨by rw [hH']; exact h1 _, ?_⟩⟩
      rw [hH']
      constructor
      · intro h
        have : σ i ∈ σ '' {i | H (x i) = 0} := by rw [h2]; exact h
        obtain ⟨j, hj, hji⟩ := this
        rw [← σ.injective hji]; exact hj
      · intro h
        have : σ i ∈ σ '' {i | H (x i) = 0} := ⟨i, h, rfl⟩
        rw [h2] at this; exact this)
    refine ⟨Θ.trans g, fun i => 1 / (k i * l i), fun i => ⟨by have := (hg i).1; have := hl i; positivity, ?_⟩⟩
    have h0 : ((1, w (σ i)) : ℝ × (Fin d → ℝ)) = (k i * l i) • g (Θ (1, v i)) := by
      rw [mul_smul, ← map_smul g, ← hxv i]; exact (hg i).2
    show g (Θ (1, v i)) = (1 / (k i * l i)) • ((1, w (σ i)) : ℝ × (Fin d → ℝ))
    rw [h0, smul_smul]
    have h1 := (hg i).1.ne'
    have h2 := (hl i).ne'
    rw [show 1 / (k i * l i) * (k i * l i) = 1 by field_simp, one_smul]

end PT4.Lnk
