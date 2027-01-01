/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.DimFour.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

The file holds elementary linear algebra in R^5. Points and linear forms are both vectors of R^5, and f.x is the standard dot product, so f.x is the value of the form f at the point x.

tri. Let x_1, ..., x_n and f_1, ..., f_n be vectors with f_i.x_i not 0 and f_i.x_j = 0 for i < j. Let the sum of c_j*x_j be 0. By strong induction on i all c_i are 0: apply f_i. The terms with j < i are 0 since c_j = 0, the terms with j > i are 0 since f_i.x_j = 0, so c_i*(f_i.x_i) = 0.

li2, li3, li4. These are tri for 2, 3 and 4 vectors. The last vector serves as its own witness, since v.v > 0 for v not 0.

solve. Let f_1, ..., f_k be independent and n + k = 5. The matrix with the rows f_j has the rank k, so its kernel has the dimension 5 - k = n. The independent vectors v_1, ..., v_n are in the kernel, so they span it. Hence every x in the kernel is a combination of the v_i.

one_zero. This is solve for n = 1 and k = 4: two non-zero common zeros of four independent forms are proportional, with a factor that is not 0.

in_plane. This is solve for n = 3 and k = 2.

meet_planes. This is one_zero for the four forms f1, f2, f3, f4.

dot3, ne_of_dot, ne_of_dot'. The dot product is bilinear; if f.x > 0, then neither x nor f is 0.

dot5 is the definition of the dot product written with five terms.

coords. This is solve for n = 5 and k = 0: five independent vectors of R^5 span R^5.

exists_frame. Five independent vectors of R^5 are a basis, and the linear map that sends v to v_0*b_0 + ... + v_4*b_4 is invertible.

pull_dot, pull_ne. For a linear automorphism g of R^5 and a form f let pull(g,f) be the vector with the coordinates f.g(e_k), where e_k is the k-th unit vector. Expand v in the unit vectors; this gives f.g(v) = pull(g,f).v. If pull(g,f) = 0, take v = g^-1(f); then f.f = 0, so f = 0.

pr, pl. A product is positive and one factor is positive; so the other factor is positive.

pos_of_sq. If p > 0 and p = t*s^2, then t > 0, since t <= 0 gives t*s^2 <= 0.
pp. If t*a > 0 and t*b > 0, then (t*a)*(t*b) = (a*b)*t^2 is positive, so a*b > 0 by pos_of_sq.

=== STATEMENTS
* tri : Let n be a natural number and x_i, f_i (i = 0, ..., n-1) vectors of R^5 with f_i.x_i not 0 for all i and f_i.x_j = 0 for all i < j. Then x_0, ..., x_(n-1) are linearly independent over R.
  Reader verdict: FAITHFUL
* li3 : Let a, b, c, p, q be in R^5 with p.a not 0, p.b = 0, p.c = 0, q.b not 0, q.c = 0 and c not 0. Then a, b, c are linearly independent.
  Reader verdict: FAITHFUL
* li4 : Let a, b, c, d, p, q, r be in R^5 with p.a not 0, p.b = p.c = p.d = 0, q.b not 0, q.c = q.d = 0, r.c not 0, r.d = 0 and d not 0. Then a, b, c, d are linearly independent.
  Reader verdict: FAITHFUL
* li2 : Let a, b, p be in R^5 with p.a not 0, p.b = 0 and b not 0. Then a, b are linearly independent.
  Reader verdict: FAITHFUL
* solve : Let n + k = 5, let v_1, ..., v_n be linearly independent in R^5, let f_1, ..., f_k be linearly independent in R^5, and let f_j.v_i = 0 for all j and i. If x in R^5 has f_j.x = 0 for all j, then x is a real linear combination of v_1, ..., v_n.
  Reader verdict: FAITHFUL
* in_plane : Let a, b, c be linearly independent and f, g linearly independent in R^5, and let f and g both have the dot product 0 with each of a, b, c, x. Then there are real p, q, r with x = p*a + q*b + r*c.
  Reader verdict: FAITHFUL
* meet_planes : Let f1, f2, f3, f4 be linearly independent in R^5, and let y and x be non-zero vectors of R^5 with f_i.y = 0 and f_i.x = 0 for i = 1, 2, 3, 4. Then there is a real s, not 0, with x = s*y.
  Reader verdict: FAITHFUL
* dot3 : Let f, a, b, c be in R^5 with f.a = f.b = f.c = 0. Then f.(p*a + q*b + r*c) = 0 for all real p, q, r.
  Reader verdict: FAITHFUL
* ne_of_dot : If f, x are in R^5 and f.x > 0, then x is not 0.
  Reader verdict: FAITHFUL
* ne_of_dot' : If f, x are in R^5 and f.x > 0, then f is not 0.
  Reader verdict: FAITHFUL
* dot5 : For all f, v in R^5, f.v = f_0*v_0 + f_1*v_1 + f_2*v_2 + f_3*v_3 + f_4*v_4.
  Reader verdict: FAITHFUL
* coords : Let b_0, ..., b_4 be linearly independent in R^5. Then for every x in R^5 there are real c_0, ..., c_4 with x = c_0*b_0 + c_1*b_1 + c_2*b_2 + c_3*b_3 + c_4*b_4.
  Reader verdict: FAITHFUL
* exists_frame : Let b_0, ..., b_4 be linearly independent in R^5. Then there is a linear bijection g of R^5 onto itself with g(v) = v_0*b_0 + v_1*b_1 + v_2*b_2 + v_3*b_3 + v_4*b_4 for all v.
  Reader verdict: FAITHFUL
* pull_dot : Let g be a linear bijection of R^5 onto itself and f, v in R^5. Then f.g(v) = pull(g,f).v, where pull(g,f) is the vector with the k-th coordinate f.g(e_k) and e_k is the k-th unit vector.
  Reader verdict: FAITHFUL
* pull_ne : Let g be a linear bijection of R^5 onto itself and f in R^5, not 0. Then pull(g,f) is not 0.
  Reader verdict: FAITHFUL
* pr : For real a, b: if a*b > 0 and a > 0, then b > 0.
  Reader verdict: FAITHFUL
* pl : For real a, b: if a*b > 0 and b > 0, then a > 0.
  Reader verdict: FAITHFUL
* pp : For real a, b, t: if t*a > 0 and t*b > 0, then a*b > 0.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4

/-- Side goals `InE (t - m)` and `¬ InE (t - m)` for t, m = numbers or j + numbers. -/
macro "ine" : tactic => `(tactic| first | decide | (unfold InE; push_cast; omega) | (unfold InE; omega))

namespace Z

/-! ## 2. Independence from triangular tables -/
/-- Points with a triangular table: f_i(x_i) is not 0, f_i(x_j) = 0 for j > i. -/
theorem tri {n : ℕ} (x f : Fin n → E5) (h1 : ∀ i, f i ⬝ᵥ x i ≠ 0) (h0 : ∀ i j, i < j → f i ⬝ᵥ x j = 0) : LinearIndependent ℝ x := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h := congrArg (fun y => f i ⬝ᵥ y) hc
    simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, smul_eq_mul] at h
    rw [Finset.sum_eq_single i] at h
    · exact (mul_eq_zero.mp h).resolve_right (h1 i)
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h' | h'
      · rw [ih j h', zero_mul]
      · rw [h0 i j h', mul_zero]
    · intro h'; exact absurd (Finset.mem_univ i) h'

/-- Three points (or three forms) and two witnesses. -/
theorem li3 {a b c p q : E5} (h1 : p ⬝ᵥ a ≠ 0) (h1b : p ⬝ᵥ b = 0) (h1c : p ⬝ᵥ c = 0) (h2 : q ⬝ᵥ b ≠ 0) (h2c : q ⬝ᵥ c = 0) (h3 : c ≠ 0) :
    LinearIndependent ℝ ![a, b, c] := by
  refine tri ![a, b, c] ![p, q, c] (fun i => ?_) (fun i j hij => ?_)
  · fin_cases i
    · exact h1
    · exact h2
    · exact fun h => h3 (dotProduct_self_eq_zero.mp h)
  · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption

/-- Four points (or four forms) and three witnesses. -/
theorem li4 {a b c d p q r : E5} (h1 : p ⬝ᵥ a ≠ 0) (h1b : p ⬝ᵥ b = 0) (h1c : p ⬝ᵥ c = 0) (h1d : p ⬝ᵥ d = 0) (h2 : q ⬝ᵥ b ≠ 0)
    (h2c : q ⬝ᵥ c = 0) (h2d : q ⬝ᵥ d = 0) (h3 : r ⬝ᵥ c ≠ 0) (h3d : r ⬝ᵥ d = 0) (h4 : d ≠ 0) : LinearIndependent ℝ ![a, b, c, d] := by
  refine tri ![a, b, c, d] ![p, q, r, d] (fun i => ?_) (fun i j hij => ?_)
  · fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact fun h => h4 (dotProduct_self_eq_zero.mp h)
  · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption

/-- Two forms that share a zero of the second only: independent. -/
theorem li2 {a b p : E5} (h1 : p ⬝ᵥ a ≠ 0) (h1b : p ⬝ᵥ b = 0) (h2 : b ≠ 0) : LinearIndependent ℝ ![a, b] := by
  refine tri ![a, b] ![p, b] (fun i => ?_) (fun i j hij => ?_)
  · fin_cases i
    · exact h1
    · exact fun h => h2 (dotProduct_self_eq_zero.mp h)
  · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption

/-! ## 3. The common zeros of k independent forms -/
/-- n independent vectors v on k independent forms f, n + k = 5: a vector on the forms f is a combination of the vectors v. -/
theorem solve {n k : ℕ} (hnk : n + k = 5) (v : Fin n → E5) (hv : LinearIndependent ℝ v) (f : Fin k → E5) (hf : LinearIndependent ℝ f)
    (h0 : ∀ j i, f j ⬝ᵥ v i = 0) (x : E5) (hx : ∀ j, f j ⬝ᵥ x = 0) : ∃ c : Fin n → ℝ, x = ∑ i, c i • v i := by
  let A : Matrix (Fin k) (Fin 5) ℝ := Matrix.of f
  have hA : ∀ y : E5, y ∈ LinearMap.ker A.mulVecLin ↔ ∀ j, f j ⬝ᵥ y = 0 := by
    intro y
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact ⟨fun h j => congrFun h j, fun h => funext h⟩
  have h1 : finrank ℝ (LinearMap.range A.mulVecLin) = k := by
    have h2 : A.rank = finrank ℝ (Submodule.span ℝ (Set.range f)) := Matrix.rank_eq_finrank_span_row A
    rw [finrank_span_eq_card hf, Fintype.card_fin] at h2
    exact h2
  have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [h1, finrank_fin_fun] at h2
  have h3 : Submodule.span ℝ (Set.range v) = LinearMap.ker A.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hA _).mpr fun j => h0 j i
    · have h5 : finrank ℝ (LinearMap.ker A.mulVecLin) = n := by omega
      rw [finrank_span_eq_card hv, Fintype.card_fin]; exact h5.symm
  have h4 : x ∈ Submodule.span ℝ (Set.range v) := by rw [h3]; exact (hA x).mpr hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h4
  exact ⟨c, hc.symm⟩

/-- The only common zero of four forms with rank 4, up to a factor. -/
theorem one_zero (f : Fin 4 → E5) (hf : LinearIndependent ℝ f) (y x : E5) (hy : ∀ j, f j ⬝ᵥ y = 0) (hx : ∀ j, f j ⬝ᵥ x = 0)
    (hy0 : y ≠ 0) (hx0 : x ≠ 0) : ∃ s : ℝ, s ≠ 0 ∧ x = s • y := by
  obtain ⟨c, hc⟩ := solve (n := 1) (k := 4) rfl (fun _ => y) (tri _ (fun _ => y) (fun _ h => hy0 (dotProduct_self_eq_zero.mp h))
    (fun i j h => absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _))) f hf (fun j _ => hy j) x hx
  rw [Fin.sum_univ_one] at hc
  exact ⟨c 0, fun h => hx0 (by rw [hc, h, zero_smul]), hc⟩

/-- A point on two independent forms that share three independent points a, b, c lies in their plane. -/
theorem in_plane {a b c x f g : E5} (hv : LinearIndependent ℝ ![a, b, c]) (hf : LinearIndependent ℝ ![f, g])
    (fa : f ⬝ᵥ a = 0) (fb : f ⬝ᵥ b = 0) (fc : f ⬝ᵥ c = 0) (fx : f ⬝ᵥ x = 0) (ga : g ⬝ᵥ a = 0) (gb : g ⬝ᵥ b = 0) (gc : g ⬝ᵥ c = 0)
    (gx : g ⬝ᵥ x = 0) : ∃ p q r : ℝ, x = p • a + q • b + r • c := by
  obtain ⟨k, hk⟩ := solve (n := 3) (k := 2) rfl ![a, b, c] hv ![f, g] hf
    (fun j i => by fin_cases j <;> fin_cases i <;> assumption) x (fun j => by fin_cases j <;> assumption)
  rw [Fin.sum_univ_three] at hk
  exact ⟨k 0, k 1, k 2, hk⟩

/-- A point x in the meet of two known 2-face planes: f1, f2 cut out the first plane, f3, f4 the second; y is a known vector in both planes. -/
theorem meet_planes {f1 f2 f3 f4 y x : E5} (hf : LinearIndependent ℝ ![f1, f2, f3, f4]) (y1 : f1 ⬝ᵥ y = 0) (y2 : f2 ⬝ᵥ y = 0)
    (y3 : f3 ⬝ᵥ y = 0) (y4 : f4 ⬝ᵥ y = 0) (x1 : f1 ⬝ᵥ x = 0) (x2 : f2 ⬝ᵥ x = 0) (x3 : f3 ⬝ᵥ x = 0) (x4 : f4 ⬝ᵥ x = 0) (hy0 : y ≠ 0)
    (hx0 : x ≠ 0) : ∃ s : ℝ, s ≠ 0 ∧ x = s • y :=
  one_zero ![f1, f2, f3, f4] hf y x (fun j => by fin_cases j <;> assumption) (fun j => by fin_cases j <;> assumption) hy0 hx0

/-- A form that vanishes on a, b, c vanishes on each combination of them. -/
theorem dot3 {f a b c : E5} (p q r : ℝ) (ha : f ⬝ᵥ a = 0) (hb : f ⬝ᵥ b = 0) (hc : f ⬝ᵥ c = 0) : f ⬝ᵥ (p • a + q • b + r • c) = 0 := by
  simp only [dotProduct_add, dotProduct_smul, ha, hb, hc, smul_zero, add_zero]

theorem ne_of_dot {f x : E5} (h : 0 < f ⬝ᵥ x) : x ≠ 0 := fun h0 => by rw [h0, dotProduct_zero] at h; exact lt_irrefl _ h

theorem ne_of_dot' {f x : E5} (h : 0 < f ⬝ᵥ x) : f ≠ 0 := fun h0 => by rw [h0, zero_dotProduct] at h; exact lt_irrefl _ h

/-! ## 4. Frames, and forms in a frame -/
theorem dot5 (f v : E5) : f ⬝ᵥ v = f 0 * v 0 + f 1 * v 1 + f 2 * v 2 + f 3 * v 3 + f 4 * v 4 := by
  simp only [dotProduct, Fin.sum_univ_five]

/-- Coordinates in five independent vectors. -/
theorem coords {b : Fin 5 → E5} (hb : LinearIndependent ℝ b) (x : E5) :
    ∃ c : Fin 5 → ℝ, x = c 0 • b 0 + c 1 • b 1 + c 2 • b 2 + c 3 • b 3 + c 4 • b 4 := by
  obtain ⟨c, hc⟩ := solve (n := 5) (k := 0) rfl b hb ![] linearIndependent_empty_type (fun j => j.elim0) x (fun j => j.elim0)
  rw [Fin.sum_univ_five] at hc
  exact ⟨c, hc⟩

/-- Five independent vectors are the frame of a linear equivalence. -/
theorem exists_frame {b : Fin 5 → E5} (hb : LinearIndependent ℝ b) :
    ∃ g : E5 ≃ₗ[ℝ] E5, ∀ v : E5, g v = v 0 • b 0 + v 1 • b 1 + v 2 • b 2 + v 3 • b 3 + v 4 • b 4 := by
  refine ⟨(basisOfLinearIndependentOfCardEqFinrank hb (by simp)).equivFun.symm, fun v => ?_⟩
  rw [Basis.equivFun_symm_apply, Fin.sum_univ_five]
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The coordinates of the form f in the frame g. -/
def pull (g : E5 ≃ₗ[ℝ] E5) (f : E5) : E5 := fun k => f ⬝ᵥ g (fun j => if k = j then 1 else 0)

theorem pull_dot (g : E5 ≃ₗ[ℝ] E5) (f v : E5) : f ⬝ᵥ g v = pull g f ⬝ᵥ v := by
  have h1 := LinearMap.pi_apply_eq_sum_univ g.toLinearMap v
  simp only [LinearEquiv.coe_coe] at h1
  rw [h1, dotProduct_sum, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_comm]; rfl

theorem pull_ne {g : E5 ≃ₗ[ℝ] E5} {f : E5} (hf : f ≠ 0) : pull g f ≠ 0 := by
  intro h
  apply hf
  have h1 := pull_dot g f (g.symm f)
  rw [h, zero_dotProduct, LinearEquiv.apply_symm_apply] at h1
  exact dotProduct_self_eq_zero.mp h1

/-! ## 5. Signs from products -/
/-- The left factor is positive, so the right factor is. -/
theorem pr {a b : ℝ} (h : 0 < a * b) (ha : 0 < a) : 0 < b := (mul_pos_iff_of_pos_left ha).mp h

/-- The right factor is positive, so the left factor is. -/
theorem pl {a b : ℝ} (h : 0 < a * b) (hb : 0 < b) : 0 < a := (mul_pos_iff_of_pos_right hb).mp h

/-- A product of slacks that is a factor times a square. -/
theorem pos_of_sq {p t s : ℝ} (hp : 0 < p) (h : p = t * s ^ 2) : 0 < t := by
  rw [h] at hp
  by_contra hn
  exact absurd hp (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) (sq_nonneg s)))

/-- Two products with a common unknown factor. -/
theorem pp {a b t : ℝ} (h1 : 0 < t * a) (h2 : 0 < t * b) : 0 < a * b :=
  pos_of_sq (mul_pos h1 h2) (by ring : t * a * (t * b) = a * b * t ^ 2)

end Z

end PT4
