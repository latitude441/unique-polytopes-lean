/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Caps.Defs
public import Library.DimSix.Main
public import Library.DimEight.Many

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. A d-polytope is the family v of its vertices in R^d: the points are in convex position and their affine span is R^d (IsPolytope). A face is a set of indices where a valid affine inequality is tight. CombEquiv v w says that a bijection of the indices carries faces to faces in both directions. ProjectivelyUnique v says that each such bijection onto the vertices of a polytope is induced by an invertible linear map of R x R^d up to positive factors at the vectors (1, v_i). In the homogeneous form, HPoly x says that the vectors x_i of a real vector space E span E, that some linear form is positive on all of them, and that for each i some linear form is 0 at x_i and positive at all other x_j. HPU x says: if E' is a finite-dimensional space of the same dimension and x' a family in E' with the same index set, such that each linear form H of E that is nonnegative on all x_i has a linear form H' of E' that is nonnegative on all x'_i and has the same zeros, then a linear isomorphism g and positive numbers k_i give x'_i = k_i g(x_i).

affine_of_homog', ce_refl, ce_symm, ce_trans, classes, nonprop. These are the statements with the names affine_of_homog', CombEquiv.refl, CombEquiv.symm, CombEquiv.trans, classes and nonprop of the module Library.DimEight.Many. That module uses its own copy of the definitions above; the copies have the same text, and `bridge_HPoly` says that the two notions HPoly are equal. The proofs in short: for affine_of_homog' take a linear form l that is positive on all x_i, identify the hyperplane l = 1 with R^d, and let v_i be the point x_i / l(x_i). The faces of v are the zero sets of the linear forms that are nonnegative on x, so HPoly and HPU give IsPolytope and ProjectivelyUnique. The relation CombEquiv is reflexive by the identity, symmetric by the inverse bijection and transitive by the composition. For classes choose one representative in each class: the set is covered by the classes, each with at most B elements, so there are at least K classes. For nonprop take a linear form H that is 0 at x_a and positive at all other x_j; if a and b were different, s H(x_a) = 0 and t H(x_b) > 0 would contradict s x_a = t x_b.

frame_lin. The space is R^5. Let c1^2 + s1^2 = 1, 0 < s, 0 < c < 1, 0 < h. The six vectors are p0 = (c1 c + s1 s, s1 c - c1 s, 0, 0, h), p1 = (c1, s1, 0, 0, h), p2 = (c1 c - s1 s, s1 c + c1 s, 0, 0, h), and r0, r1, r2 with the same numbers in the coordinates 3, 4 and with the height h. So the first two coordinates of p0, p2 are the unit vector (c1, s1) turned by the same angle in the two directions, and p0 + p2 = 2 c (c1, s1, 0, 0) + 2 h e_5. The same holds for r0, r1, r2, so there is the one relation
p0 - 2 c p1 + p2 - r0 + 2 c r1 - r2 = 0.
Let A p_i = C_i B p_i and A r_i = D_i B r_i with B injective. Apply A to the relation and cancel B:
C_0 p0 - 2 c C_1 p1 + C_2 p2 - D_0 r0 + 2 c D_1 r1 - D_2 r2 = 0.
Take the coordinates 1 and 2. The part orthogonal to (c1, s1) gives s (C_0 - C_2) = 0, so C_0 = C_2. The part along (c1, s1) gives c (C_0 + C_2 - 2 C_1) = 0, so C_1 = C_0. The coordinates 3 and 4 give D_0 = D_2 and D_1 = D_0 in the same way. The coordinate 5 is then 2 h (1 - c)(C_0 - D_0) = 0, so D_0 = C_0. Hence A and C_0 B agree at the six vectors. These vectors span R^5: p0 and p1 span the first plane modulo the last coordinate since s is not 0, r0 and r1 do this for the second plane, and p0 - 2 c p1 + p2 = 2 h (1 - c) e_5. The Lean proof writes down the coefficients of a general vector x. So A x = C_0 B x for all x.

one_scale. Put th = 2 pi / n. By ang_small the angles of the residues 0, 1, 2 are 0, th, 2 th, since n > 2. So the vertices v_0, v_1, v_2 of the first polygon have the angles th/2, 3 th/2, 5 th/2 and the height h = cos(th/2), and the same holds for the vertices u_0, u_1, u_2 of the second polygon. Use frame_lin with c = cos th, s = sin th and (c1, s1) = (cos(3 th/2), sin(3 th/2)); the addition formulas give the vectors in the form above. For n >= 7 we have 0 < th < 1 (th_bd), so s > 0, 0 < c < 1 and h > 0. The result is A x = C(v_0) B x for all x.

=== STATEMENTS
* affine_of_homog' : Let I be a finite index set, E a finite-dimensional real vector space of dimension d + 1, and x : I -> E a family with HPoly x and HPU x. Then there are a family v : I -> R^d, a linear isomorphism Theta : R x R^d -> E and real numbers t_i with t_i > 0 and x_i = t_i Theta(1, v_i) for all i, such that v is a d-polytope (IsPolytope) and v is projectively unique (ProjectivelyUnique).
  Reader verdict: FAITHFUL
* ce_refl : For every family v : I -> R^d (I any index set, no assumption on v), CombEquiv v v.
  Reader verdict: FAITHFUL
* ce_symm : For families v : I -> R^d and w : J -> R^d: if CombEquiv v w, then CombEquiv w v.
  Reader verdict: FAITHFUL
* ce_trans : For families v : I -> R^d, w : J -> R^d and u : L -> R^d: if CombEquiv v w and CombEquiv w u, then CombEquiv v u.
  Reader verdict: FAITHFUL
* classes : Let A be a finite set and R a relation on A that is reflexive, symmetric and transitive (three hypotheses). Let B > 0 be a natural number such that for each a in A the set of the b with R a b has at most B elements, and let K be a natural number with K B <= |A|. Then there is a map phi : {0,...,K-1} -> A such that R (phi t) (phi t') is false for all t, t' with t not equal to t'.
  Reader verdict: FAITHFUL
* nonprop : Let x : I -> E be a family with HPoly x in a real vector space E, let a, b be indices and s > 0, t > 0 real numbers with s x_a = t x_b. Then a = b.
  Reader verdict: FAITHFUL
* one_scale : Let n >= 7, let K be an index set and z : K -> (Z/n) x (Z/n) any map (it does not occur in the vectors used). Let A and B be linear maps from R^5 to a real vector space W, with B injective. Let the six places be v_0, v_1, v_2 (vertices 0, 1, 2 of the first polygon) and u_0, u_1, u_2 (of the second polygon), and let C be a real number for each place, with no sign condition, such that A x = C(q) B x for the vector x of each place q. Then A x = C(v_0) B x for all x in R^5.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4.Cap.Cnt

open PU6 (HPoly HPU IsPolytope ProjectivelyUnique CombEquiv IsFace IsCombIso dual_coord)

/-! ## 1. The text of module Library.DimEight.Many, over the definitions of PU6) -/
/-- from the homogeneous form to the affine form, with the transition map -/
theorem affine_of_homog' {ι : Type} [Fintype ι] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
    (hd : finrank ℝ E = d + 1) (x : ι → E) (hx : HPoly x) (hu : HPU x) :
    ∃ (v : ι → Fin d → ℝ) (Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E) (t : ι → ℝ), (∀ i, 0 < t i ∧ x i = t i • Θ (1, v i)) ∧
      IsPolytope v ∧ ProjectivelyUnique v := PU8M.affine_of_homog' hd x (by rw [← PU6.Lib.bridge_HPoly]; exact hx) hu

theorem ce_refl {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) : CombEquiv v v := PU8M.CombEquiv.refl v

theorem ce_symm {ι κ : Type} {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} (h : CombEquiv v w) : CombEquiv w v := PU8M.CombEquiv.symm h

theorem ce_trans {ι κ μ : Type} {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} {u : μ → Fin d → ℝ} (h : CombEquiv v w) (h' : CombEquiv w u) :
    CombEquiv v u := PU8M.CombEquiv.trans h h'

/-- a finite set with classes of size at most B has at least (size)/B classes -/
theorem classes {α : Type} [Fintype α] (R : α → α → Prop) (h1 : ∀ a, R a a) (h2 : ∀ a b, R a b → R b a) (h3 : ∀ a b c, R a b → R b c → R a c)
    (B : ℕ) (hB : 0 < B) (hc : ∀ a, Nat.card {b // R a b} ≤ B) (K : ℕ) (hK : K * B ≤ Fintype.card α) :
    ∃ φ : Fin K → α, ∀ t t', t ≠ t' → ¬ R (φ t) (φ t') := PU8M.classes R h1 h2 h3 B hB hc K hK

/-- the vectors of a homogeneous polytope lie on different rays -/
theorem nonprop {ι E : Type} [AddCommGroup E] [Module ℝ E] {x : ι → E} (h : HPoly x) (a b : ι) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (e : s • x a = t • x b) : a = b := PU8M.nonprop (by rw [← PU6.Lib.bridge_HPoly]; exact h) a b s t hs ht e

/-! ## 2. The frame -/
/-- the frame in coordinates: two linear maps that agree up to a factor on each of the six vectors agree up to one factor -/
theorem frame_lin {W : Type} [AddCommGroup W] [Module ℝ W] (A B : E5 →ₗ[ℝ] W) (hB : Function.Injective B) (c s c1 s1 h : ℝ)
    (e1 : c1 * c1 + s1 * s1 = 1) (hs : 0 < s) (hc : 0 < c) (hc1 : c < 1) (hh : 0 < h) (p0 p1 p2 r0 r1 r2 : E5)
    (P0 : p0 = ![c1 * c + s1 * s, s1 * c - c1 * s, 0, 0, h]) (P1 : p1 = ![c1, s1, 0, 0, h]) (P2 : p2 = ![c1 * c - s1 * s, s1 * c + c1 * s, 0, 0, h])
    (R0 : r0 = ![0, 0, c1 * c + s1 * s, s1 * c - c1 * s, h]) (R1 : r1 = ![0, 0, c1, s1, h]) (R2 : r2 = ![0, 0, c1 * c - s1 * s, s1 * c + c1 * s, h])
    (C0 C1 C2 D0 D1 D2 : ℝ) (a0 : A p0 = C0 • B p0) (a1 : A p1 = C1 • B p1) (a2 : A p2 = C2 • B p2)
    (b0 : A r0 = D0 • B r0) (b1 : A r1 = D1 • B r1) (b2 : A r2 = D2 • B r2) : ∀ x, A x = C0 • B x := by
  -- the relation
  have rel : p0 - (2 * c) • p1 + p2 - r0 + (2 * c) • r1 - r2 = 0 := by
    rw [P0, P1, P2, R0, R1, R2]
    ext i; fin_cases i <;> simp <;> ring
  have V : C0 • p0 - (2 * c * C1) • p1 + C2 • p2 - D0 • r0 + (2 * c * D1) • r1 - D2 • r2 = 0 := by
    apply hB
    have e := congrArg A rel
    simp only [map_add, map_sub, map_smul, map_zero, a0, a1, a2, b0, b1, b2] at e
    rw [map_zero, ← e]
    simp only [map_add, map_sub, map_smul]
    module
  have v0 := congrFun V 0
  have v1 := congrFun V 1
  have v2 := congrFun V 2
  have v3 := congrFun V 3
  have v4 := congrFun V 4
  rw [P0, P1, P2, R0, R1, R2] at v0 v1 v2 v3 v4
  simp at v0 v1 v2 v3 v4
  have k1 : C0 = C2 := by
    have : s * (C0 - C2) = 0 := by linear_combination s1 * v0 - c1 * v1 + (- s * (C0 - C2)) * e1
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hs.ne'
    · linarith
  have k2 : D0 = D2 := by
    have : s * (D0 - D2) = 0 := by linear_combination - s1 * v2 + c1 * v3 + (- s * (D0 - D2)) * e1
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hs.ne'
    · linarith
  have k3 : C1 = C0 := by
    have : c * (C0 + C2 - 2 * C1) = 0 := by linear_combination c1 * v0 + s1 * v1 + (- c * (C0 + C2 - 2 * C1)) * e1
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hc.ne'
    · linarith
  have k4 : D1 = D0 := by
    have : c * (D0 + D2 - 2 * D1) = 0 := by linear_combination - c1 * v2 - s1 * v3 + (- c * (D0 + D2 - 2 * D1)) * e1
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hc.ne'
    · linarith
  have k5 : D0 = C0 := by
    rw [← k1, ← k2, k3, k4] at v4
    have : (2 * h * (1 - c)) * (C0 - D0) = 0 := by linear_combination v4
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (mul_pos (by linarith) (by linarith)).ne'
    · linarith
  -- the six vectors span
  intro x
  obtain ⟨α, hα⟩ : ∃ α, α = (x 0 * s1 - x 1 * c1) / s := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ((c1 * c + s1 * s) * x 1 - (s1 * c - c1 * s) * x 0) / s := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (x 2 * s1 - x 3 * c1) / s := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ((c1 * c + s1 * s) * x 3 - (s1 * c - c1 * s) * x 2) / s := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (x 4 - (α + β + γ + δ) * h) / (2 * h * (1 - c)) := ⟨_, rfl⟩
  have hα' : α * s = x 0 * s1 - x 1 * c1 := by rw [hα, div_mul_cancel₀ _ hs.ne']
  have hβ' : β * s = (c1 * c + s1 * s) * x 1 - (s1 * c - c1 * s) * x 0 := by rw [hβ, div_mul_cancel₀ _ hs.ne']
  have hγ' : γ * s = x 2 * s1 - x 3 * c1 := by rw [hγ, div_mul_cancel₀ _ hs.ne']
  have hδ' : δ * s = (c1 * c + s1 * s) * x 3 - (s1 * c - c1 * s) * x 2 := by rw [hδ, div_mul_cancel₀ _ hs.ne']
  have hε' : ε * (2 * h * (1 - c)) = x 4 - (α + β + γ + δ) * h := by
    rw [hε, div_mul_cancel₀ _ (mul_pos (by linarith) (by linarith)).ne']
  have ex : x = α • p0 + β • p1 + γ • r0 + δ • r1 + ε • (p0 - (2 * c) • p1 + p2) := by
    rw [P0, P1, P2, R0, R1]
    ext i
    fin_cases i
    · simp
      apply mul_left_cancel₀ hs.ne'
      linear_combination - (c1 * c + s1 * s) * hα' - c1 * hβ' - s * x 0 * e1
    · simp
      apply mul_left_cancel₀ hs.ne'
      linear_combination - (s1 * c - c1 * s) * hα' - s1 * hβ' - s * x 1 * e1
    · simp
      apply mul_left_cancel₀ hs.ne'
      linear_combination - (c1 * c + s1 * s) * hγ' - c1 * hδ' - s * x 2 * e1
    · simp
      apply mul_left_cancel₀ hs.ne'
      linear_combination - (s1 * c - c1 * s) * hγ' - s1 * hδ' - s * x 3 * e1
    · simp
      linear_combination - hε'
  rw [ex]
  simp only [map_add, map_sub, map_smul, a0, a1, a2, b0, b1, ← k1, k3, k4, k5]
  module

theorem ang_small {n : ℕ} (k : ℕ) (hk : k < n) : ang ((k : ℕ) : ZMod n) = k * th n := by
  unfold ang; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

theorem th_bd {n : ℕ} (hn : 7 ≤ n) : 0 < th n ∧ th n < 1 := by
  have h7 : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have h1 := Real.pi_gt_three
  have h2 := Real.pi_lt_d2
  unfold th
  exact ⟨by positivity, by rw [div_lt_iff₀ h0]; linarith⟩

/-- the places of the frame v_0, v_1, v_2, u_0, u_1, u_2 -/
def fr (n : ℕ) (κ : Type) : Fin 3 ⊕ Fin 3 → Vx n κ := Sum.elim (fun i => .inl (.inl ((i : ℕ) : ZMod n))) (fun i => .inl (.inr ((i : ℕ) : ZMod n)))

/-- two linear maps that agree up to a factor on each of the six vectors of the frame agree up to one factor -/
theorem one_scale {n : ℕ} (hn : 7 ≤ n) {κ : Type} (z : κ → Cl n) {W : Type} [AddCommGroup W] [Module ℝ W] (A B : E5 →ₗ[ℝ] W) (hB : Function.Injective B)
    (C : Fin 3 ⊕ Fin 3 → ℝ) (h : ∀ q, A (vx z (fr n κ q)) = C q • B (vx z (fr n κ q))) : ∀ x, A x = C (.inl 0) • B x := by
  obtain ⟨t0, t1⟩ := th_bd hn
  have hp := Real.pi_gt_three
  have hs : 0 < Real.sin (th n) := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith)
  have hc : 0 < Real.cos (th n) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hh : 0 < Real.cos (th n / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc1 : Real.cos (th n) < 1 := by
    have := Real.sin_sq_add_cos_sq (th n)
    have := mul_pos hs hs
    nlinarith
  have g0 : ang (((0 : Fin 3) : ℕ) : ZMod n) = 0 := by rw [ang_small _ (by simp; omega)]; simp
  have g1 : ang (((1 : Fin 3) : ℕ) : ZMod n) = th n := by rw [ang_small _ (by simp; omega)]; simp
  have g2 : ang (((2 : Fin 3) : ℕ) : ZMod n) = 2 * th n := by rw [ang_small _ (by simp; omega)]; simp
  have c0 : Real.cos (0 + th n / 2) = Real.cos (th n + th n / 2) * Real.cos (th n) + Real.sin (th n + th n / 2) * Real.sin (th n) := by
    rw [← Real.cos_sub]; congr 1; ring
  have s0 : Real.sin (0 + th n / 2) = Real.sin (th n + th n / 2) * Real.cos (th n) - Real.cos (th n + th n / 2) * Real.sin (th n) := by
    rw [← Real.sin_sub]; congr 1; ring
  have c2 : Real.cos (2 * th n + th n / 2) = Real.cos (th n + th n / 2) * Real.cos (th n) - Real.sin (th n + th n / 2) * Real.sin (th n) := by
    rw [← Real.cos_add]; congr 1; ring
  have s2 : Real.sin (2 * th n + th n / 2) = Real.sin (th n + th n / 2) * Real.cos (th n) + Real.cos (th n + th n / 2) * Real.sin (th n) := by
    rw [← Real.sin_add]; congr 1; ring
  refine frame_lin A B hB (Real.cos (th n)) (Real.sin (th n)) (Real.cos (th n + th n / 2)) (Real.sin (th n + th n / 2)) (Real.cos (th n / 2))
    (by have := Real.sin_sq_add_cos_sq (th n + th n / 2); nlinarith) hs hc hc1 hh _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ (C (.inl 0)) (C (.inl 1)) (C (.inl 2)) (C (.inr 0)) (C (.inr 1)) (C (.inr 2))
    (h (.inl 0)) (h (.inl 1)) (h (.inl 2)) (h (.inr 0)) (h (.inr 1)) (h (.inr 2))
  · show VE (((0 : Fin 3) : ℕ) : ZMod n) = _
    unfold VE; rw [g0, c0, s0]
  · show VE (((1 : Fin 3) : ℕ) : ZMod n) = _
    unfold VE; rw [g1]
  · show VE (((2 : Fin 3) : ℕ) : ZMod n) = _
    unfold VE; rw [g2, c2, s2]
  · show UE (((0 : Fin 3) : ℕ) : ZMod n) = _
    unfold UE; rw [g0, c0, s0]
  · show UE (((1 : Fin 3) : ℕ) : ZMod n) = _
    unfold UE; rw [g1]
  · show UE (((2 : Fin 3) : ℕ) : ZMod n) = _
    unfold UE; rw [g2, c2, s2]

end PT4.Cap.Cnt
