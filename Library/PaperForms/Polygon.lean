/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridForms.Parallel
public import Library.GridForms.Facets
public import Library.LinkedCaps.Levels
public import Library.NumberFields.Unique

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemmas 3.6, 4.1, 4.2 and 5.2, "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

Objects. W is a real vector space of dimension 3, W* its dual, o a vector of W, vs_i (i modulo n) vectors of W and alpha_t (t modulo n) forms on W. The property Pol(vs, o, alpha) says: dim W = 3; alpha_t(o) = 1 for all t; alpha_t(vs_i) >= 0 for all t, i; and alpha_t(vs_i) = 0 if and only if t = i or t = i+1. Thus vs_i lies on the two consecutive lines alpha_i = 0 and alpha_(i+1) = 0. In the application W is the span of the vectors of the column vertices (or of the row vertices) of a polytope, and alpha_t is the restriction of the form of a facet.

The property Pol.
sm: a number k with 0 < k < 5 <= n is not divisible by n, so it is not 0 modulo n. This is used to see that the indices i-1, i, i+1, i+2, i+3 are different.
Pol.li: let a o + b vs_i + c vs_(i+1) = 0. The form alpha_(i+1) is 0 at vs_i and at vs_(i+1) and 1 at o, so a = 0. The form alpha_i is 0 at vs_i and not 0 at vs_(i+1), so c = 0. The form alpha_(i+2) is not 0 at vs_i, so b = 0.
Pol.comb and Pol.ext: by Pol.li and dim W = 3 the vectors o, vs_i, vs_(i+1) are a basis. So each vector is a combination of them, and a form is known from its values at them.
Pol.frame: take the dual basis to o, vs_0, vs_1. A form f with f(o) = 1 is given by the two values f(vs_0), f(vs_1), which are arbitrary. The map gamma(q) = the form with the values 1, p_1 + q_1 u_1 + q_2 v_1, p_2 + q_1 u_2 + q_2 v_2 is affine. As u_1 v_2 - u_2 v_1 is not 0, the 2 by 2 linear system for q has exactly one solution, so gamma is injective and its image is {f : f(o) = 1}.
Pol.line: both alpha_s and alpha_(s+1) have the value 1 at o and 0 at vs_s, so all points of their affine line have these values. Conversely let f(o) = 1 and f(vs_s) = 0. The number alpha_s(vs_(s+1)) is not 0. The point of the line with the parameter 1 - f(vs_(s+1))/alpha_s(vs_(s+1)) agrees with f at o, vs_s and vs_(s+1), so it is f by Pol.ext.
Pol.injective: if alpha_t = alpha_t', the two forms have the same zeros vs_(t-1), vs_t and vs_(t'-1), vs_t'. As 2 is not 0 modulo n, the sets {t-1, t} and {t'-1, t'} agree only for t = t'.
Pol.convex: the points alpha_t of W* are the vertices of a convex polygon in the plane {f(o) = 1} in their cyclic order. All alpha_t are in this plane, and they are different by Pol.injective. For each s the evaluation at vs_s is a linear function on W* that is >= 0 at all alpha_t and is 0 exactly at t = s and t = s+1. Each alpha_t is an extreme point of the hull: let a f + b g = alpha_t with f, g in the hull, a, b > 0, a + b = 1. The values of f and g at all vs_i are >= 0 and their values at o are 1. As alpha_t is 0 at vs_(t-1) and vs_t, f is 0 there too, so f = alpha_t by Pol.ext. Conversely an extreme point of the hull of a finite set is in the set. Last, let t, t' be different from s and s+1. Then alpha_t(vs_s) and alpha_t'(vs_s) are positive, and alpha_t' - (alpha_t'(vs_s)/alpha_t(vs_s)) (alpha_t - alpha_s) has the value 0 at vs_s, which shows that alpha_t and alpha_t' are strictly on the same side of the line through alpha_s and alpha_(s+1).

The four lemmas for the regular grid. Here n >= 42 is prime to 5, th = 2 pi/n, the cells are pairs (t,r) modulo n, S is a set of caps that satisfies the condition Allowed, P is the family of the 8n + |S| points of R^4 (the columns v_t, the rows u_r and the caps), and phi_(t,r) is the affine function of the cell (t,r). A cell is open if no cap of the family is negative at it.
lem_facets (Lemma 3.6). (a) At an open cell phi_(t,r) is >= 0 at all points, and its zeros are v_(t-1), v_t, u_(r-1), u_r and the caps with (t,r) in the rim. The face is a facet: the four points v_(t-1), v_t, u_(r-1), u_r are affinely independent, because a relation among them is killed by the functions of the cells (t+1,r), (t-1,r), (t,r+1), (t,r-1), each of which is 0 at three of them and not at the fourth. So the affine span has dimension 3. (b) The theorems theorem1 and theorem1_hull for the family of points say that the points are different, span R^4 and are the vertices of their hull; capSet_iff identifies the points with cap names with the set CapSet S, and counting gives 8n + |S|.
lem_planes (Lemma 4.1). lemma_4_2 of the library treats all families that are combinatorially isomorphic to the points of S; its parts on the columns and on the rows give that the vectors (1, q(v_t)) span a space of dimension 3 and that the vectors (1, q(u_r)) do.
lem_centre (Lemma 4.2). Let V and U be the spans of the vectors of the columns and of the rows for the image q. A family psi of cell forms with the sign property is turned into factors by cellForms_iff. The lemmas sides and planes give the values of a form on V and on U, the lemma centre gives the common vector o of V and U, and col_prop shows that the restriction to V of a rescaled form depends only on the column t, and the restriction to U only on the row r. The factor is c_s = 1/psi_s(o) at an open cell (psi_s(o) > 0) and 1 at the other cells. Since dim V + dim U = 3 + 3 = 5 + 1 and V + U is the whole space, V meets U in a space of dimension 1, which is span{o}.
lem_regular (Lemma 5.2). The lemma levels gives alpha_t(v_i) = s_i A(t - i) with s_i > 0, where A(t-i) = cos(th/2)(1 - a_t . v_i) and a_t = (cos t th, sin t th) (lemma A_dot). By Pol.frame for the columns there is an injective affine map gamma from R^2 onto the plane {f(o) = 1} whose values at v_0 and v_1 are s_0 cos(th/2)(1 - q . v_0) and s_1 cos(th/2)(1 - q . v_1); the determinant that must not be 0 is a positive multiple of det(v_0, v_1) = sin(th)/cos(th/2)^2. For q = a_t these values are those of alpha_t, so gamma(a_t) = alpha_t by Pol.ext (lemma side_regular). The rows are treated in the same way.

=== STATEMENTS
* sm : For n >= 5 and a natural number k with 0 < k < 5, k is not 0 modulo n.
  Reader verdict: FAITHFUL
* Pol.li : For n >= 5 and Pol(vs, o, alpha) (dim W = 3; alpha_t(o) = 1; alpha_t(vs_i) >= 0; alpha_t(vs_i) = 0 iff t = i or t = i+1; indices modulo n): for each i the vectors o, vs_i, vs_(i+1) are linearly independent.
  Reader verdict: FAITHFUL
* Pol.ext : For n >= 5, Pol(vs, o, alpha) and any i: two linear forms on W that agree at o, vs_i and vs_(i+1) are equal.
  Reader verdict: FAITHFUL
* Pol.comb : For n >= 5, Pol(vs, o, alpha), any i and any y in W: there are real numbers a, b, c with y = a o + b vs_i + c vs_(i+1).
  Reader verdict: FAITHFUL
* Pol.frame : For n >= 5, Pol(vs, o, alpha) and p, u, v in R^2 with u_1 v_2 - u_2 v_1 not 0: there is an injective affine map gamma from R^2 to W* with image {f : f(o) = 1} such that for all q in R^2 gamma(q)(o) = 1, gamma(q)(vs_0) = p_1 + q_1 u_1 + q_2 v_1 and gamma(q)(vs_1) = p_2 + q_1 u_2 + q_2 v_2.
  Reader verdict: FAITHFUL
* Pol.line : For n >= 5, Pol(vs, o, alpha), any s and any form f on W: f is on the affine line through alpha_s and alpha_(s+1) if and only if f(o) = 1 and f(vs_s) = 0.
  Reader verdict: FAITHFUL
* Pol.injective : For n >= 5 and Pol(vs, o, alpha) the map t -> alpha_t is injective on the integers modulo n.
  Reader verdict: FAITHFUL
* Pol.convex : For n >= 5 and Pol(vs, o, alpha), ConvexGon(o, alpha) holds: alpha_t(o) = 1 for all t; alpha is injective; the extreme points of the convex hull of the alpha_t in W* are exactly the alpha_t; for each s some linear function on W* is >= 0 at all alpha_t and is 0 exactly at t = s and t = s+1; and for t, t' different from s and s+1 the points alpha_t and alpha_t' are strictly on the same side of the affine line through alpha_s and alpha_(s+1).
  Reader verdict: FAITHFUL
* lem_facets : Let n >= 42 be prime to 5 and S Allowed. (a) For each open cell (t,r): phi_(t,r) >= 0 at all named points; its zero set among the names is v_(t-1), v_t, u_(r-1), u_r and the cap names at which phi_(t,r) is 0; this set is a facet (a face whose affine span has dimension 3). (b) The names have different points, the points affinely span R^4, the extreme points of their convex hull are exactly the points, the number of names and the number of points are 8n + |S|, and the points with cap names are exactly CapSet S.
  Reader verdict: FAITHFUL
* lem_planes : Let n >= 42 be prime to 5, S Allowed, q a family in R^4 with any name type and s a combinatorial isomorphism from the named points of S to q (q is not assumed to be a polytope). The span of the vectors (1, q(s v_t)), over the column names, has dimension 3, and so has the span of the (1, q(s u_r)), over the row names.
  Reader verdict: FAITHFUL
* lem_centre : With the data of lem_planes let psi be a family of linear forms on R x R^4, one for each cell, such that for each open cell psi is 0 at the vectors of the facet names of the cell and positive at all others. There are a vector o, numbers c_s > 0 for all cells s, forms alpha_t on V and beta_r on U such that V meets U exactly in span{o}, o is not 0, V + U is the whole space, the scaled forms c_s psi_s have again the sign property, o is in V and in U, alpha_t(o) = 1 and beta_r(o) = 1 for all t, r, and for each open cell (t,r) the form c psi_(t,r) restricts to alpha_t on V and to beta_r on U. (That s is a combinatorial isomorphism is a hypothesis that the proof does not use.)
  Reader verdict: FAITHFUL
* lem_regular : With the data of lem_planes, forms psi with the sign property of lem_centre, and any o, alpha, beta with o in V and U, alpha_t(o) = beta_r(o) = 1 and psi_(t,r) restricting to alpha_t and beta_r at open cells: there is an injective affine map from R^2 to the dual of V with image {f : f(o) = 1} that sends (cos t th, sin t th) to alpha_t for all t, and one from R^2 to the dual of U with image {f : f(o) = 1} that sends (cos r th, sin r th) to beta_r for all r.
  Reader verdict: FAITHFUL
-/

/-!
Statements of Sections 3 to 5 of the paper: Lemma lem:facets, Lemma lem:planes,
Lemma lem:centre, Lemma lem:parallel (PT4.PapForm.lemma_5_1), Lemma lem:regular.
Section 1 of this file is linear algebra of the "polar polygon" in a space of dimension 3; the file Reduction uses it too.
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

open scoped Affine

namespace PaperU

section polar

variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℝ W] {vs : ZMod n → W} {o : W} {α : ZMod n → Dual ℝ W}

/-- vs = vertices of one factor, o = the common point, alpha_t = the form of the side with the vertices vs (t-1), vs t, with the value 1 at o -/
structure Pol (vs : ZMod n → W) (o : W) (α : ZMod n → Dual ℝ W) : Prop where
  h3 : finrank ℝ W = 3
  one : ∀ t, α t o = 1
  pos : ∀ t i, 0 ≤ α t (vs i)
  zer : ∀ t i, α t (vs i) = 0 ↔ t = i ∨ t = i + 1

theorem sm (hn : 5 ≤ n) (k : ℕ) (h0 : 0 < k) (h1 : k < 5) : ((k : ℕ) : ZMod n) ≠ 0 := PT4.Red.nz k h0 (by omega)

/-- o, vs i, vs (i+1) are independent: the forms i+1, i, i+2 separate them -/
theorem Pol.li (hn : 5 ≤ n) (h : Pol vs o α) (i : ZMod n) : LinearIndependent ℝ ![o, vs i, vs (i + 1)] := by
  have s1 : (1 : ZMod n) ≠ 0 := by simpa using sm hn 1 (by norm_num) (by norm_num)
  have s2 : (2 : ZMod n) ≠ 0 := by simpa using sm hn 2 (by norm_num) (by norm_num)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have hg : g 0 • o + g 1 • vs i + g 2 • vs (i + 1) = 0 := hg
  have E : ∀ t, g 0 + g 1 * α t (vs i) + g 2 * α t (vs (i + 1)) = 0 := fun t => by
    have := congrArg (α t) hg
    simpa only [map_add, map_smul, smul_eq_mul, h.one, mul_one, map_zero] using this
  have a1 := E (i + 1)
  rw [(h.zer (i + 1) i).2 (.inr rfl), (h.zer (i + 1) (i + 1)).2 (.inl rfl)] at a1
  have g0 : g 0 = 0 := by linarith
  have a2 := E i
  rw [(h.zer i i).2 (.inl rfl), g0] at a2
  have n1 : α i (vs (i + 1)) ≠ 0 := fun e => by
    rcases (h.zer _ _).1 e with e | e
    · exact s1 (by linear_combination -e)
    · exact s2 (by linear_combination -e)
  have g2 : g 2 = 0 := (mul_eq_zero.1 (by linarith : g 2 * α i (vs (i + 1)) = 0)).resolve_right n1
  have a3 := E (i + 2)
  rw [g0, g2] at a3
  have n2 : α (i + 2) (vs i) ≠ 0 := fun e => by
    rcases (h.zer _ _).1 e with e | e
    · exact s2 (by linear_combination e)
    · exact s1 (by linear_combination e)
  have g1 : g 1 = 0 := (mul_eq_zero.1 (by linarith : g 1 * α (i + 2) (vs i) = 0)).resolve_right n2
  intro k
  fin_cases k
  exacts [g0, g1, g2]

/-- the basis o, vs i, vs (i+1) -/
noncomputable def Pol.bas (hn : 5 ≤ n) (h : Pol vs o α) (i : ZMod n) : Basis (Fin 3) ℝ W :=
  basisOfLinearIndependentOfCardEqFinrank (h.li hn i) (by rw [h.h3, Fintype.card_fin])

theorem Pol.bas_eq (hn : 5 ≤ n) (h : Pol vs o α) (i : ZMod n) : h.bas hn i 0 = o ∧ h.bas hn i 1 = vs i ∧ h.bas hn i 2 = vs (i + 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Pol.bas]

/-- two forms with the same values at o, vs i, vs (i+1) are equal -/
theorem Pol.ext (hn : 5 ≤ n) (h : Pol vs o α) (i : ZMod n) {f g : Dual ℝ W} (h0 : f o = g o) (h1 : f (vs i) = g (vs i)) (h2 : f (vs (i + 1)) = g (vs (i + 1))) : f = g := by
  obtain ⟨b0, b1, b2⟩ := h.bas_eq hn i
  refine (h.bas hn i).ext fun k => ?_
  fin_cases k
  · show f (h.bas hn i 0) = g (h.bas hn i 0); rw [b0, h0]
  · show f (h.bas hn i 1) = g (h.bas hn i 1); rw [b1, h1]
  · show f (h.bas hn i 2) = g (h.bas hn i 2); rw [b2, h2]

/-- each vector is a combination of o, vs i, vs (i+1) -/
theorem Pol.comb (hn : 5 ≤ n) (h : Pol vs o α) (i : ZMod n) (y : W) : ∃ a b c : ℝ, y = a • o + b • vs i + c • vs (i + 1) := by
  obtain ⟨b0, b1, b2⟩ := h.bas_eq hn i
  have := (h.bas hn i).sum_repr y
  rw [Fin.sum_univ_three, b0, b1, b2] at this
  exact ⟨_, _, _, this.symm⟩

/-- an affine map of the plane to the plane E = {f : f(o) = 1} with given values at vs 0 and vs 1; a bijection if the determinant is not 0 -/
theorem Pol.frame (hn : 5 ≤ n) (h : Pol vs o α) (p u v : ℝ × ℝ) (hD : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    ∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ W, Function.Injective γ ∧ Set.range γ = {f | f o = 1} ∧
      ∀ q, γ q o = 1 ∧ γ q (vs 0) = p.1 + q.1 * u.1 + q.2 * v.1 ∧ γ q (vs (0 + 1)) = p.2 + q.1 * u.2 + q.2 * v.2 := by
  obtain ⟨b0, b1, b2⟩ := h.bas_eq hn 0
  let b := h.bas hn 0
  let L : (ℝ × ℝ) →ₗ[ℝ] Dual ℝ W := (LinearMap.fst ℝ ℝ ℝ).smulRight (u.1 • b.coord 1 + u.2 • b.coord 2) + (LinearMap.snd ℝ ℝ ℝ).smulRight (v.1 • b.coord 1 + v.2 • b.coord 2)
  let γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ W := L.toAffineMap + AffineMap.const ℝ (ℝ × ℝ) (b.coord 0 + p.1 • b.coord 1 + p.2 • b.coord 2)
  have val : ∀ q (k : Fin 3), γ q (b k) = ![1, p.1 + q.1 * u.1 + q.2 * v.1, p.2 + q.1 * u.2 + q.2 * v.2] k := by
    intro q k
    have e : γ q = q.1 • (u.1 • b.coord 1 + u.2 • b.coord 2) + q.2 • (v.1 • b.coord 1 + v.2 • b.coord 2) + (b.coord 0 + p.1 • b.coord 1 + p.2 • b.coord 2) := rfl
    rw [e]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Basis.coord_apply, Basis.repr_self, smul_eq_mul]
    fin_cases k <;> simp <;> ring
  have V : ∀ q, γ q o = 1 ∧ γ q (vs 0) = p.1 + q.1 * u.1 + q.2 * v.1 ∧ γ q (vs (0 + 1)) = p.2 + q.1 * u.2 + q.2 * v.2 := fun q => by
    have v0 := val q 0
    have v1 := val q 1
    have v2 := val q 2
    rw [show b 0 = o from b0] at v0
    rw [show b 1 = vs 0 from b1] at v1
    rw [show b 2 = vs (0 + 1) from b2] at v2
    exact ⟨v0, v1, v2⟩
  refine ⟨γ, fun q q' e => ?_, ?_, V⟩
  · refine PT4.Red.aff_inj (p := p) hD (Prod.ext ?_ ?_)
    · show p.1 + q.1 * u.1 + q.2 * v.1 = p.1 + q'.1 * u.1 + q'.2 * v.1
      rw [← (V q).2.1, ← (V q').2.1, e]
    · show p.2 + q.1 * u.2 + q.2 * v.2 = p.2 + q'.1 * u.2 + q'.2 * v.2
      rw [← (V q).2.2, ← (V q').2.2, e]
  · ext f
    constructor
    · rintro ⟨q, rfl⟩; exact (V q).1
    · intro hf
      obtain ⟨q, hq⟩ := PT4.Red.aff_surj (p := p) hD (f (vs 0), f (vs (0 + 1)))
      refine ⟨q, h.ext hn 0 ((V q).1.trans (Eq.symm hf)) ?_ ?_⟩
      · rw [(V q).2.1]; exact congrArg Prod.fst hq
      · rw [(V q).2.2]; exact congrArg Prod.snd hq

/-- (eq:convex) in words: the points alpha_t lie in the plane E = {f : f(o) = 1}, they are different, they are exactly the vertices of their convex hull, for each s a linear function on
W* is >= 0 at all of them and 0 exactly at alpha_s and alpha_(s+1) (so these two are joined by a side), and all others lie strictly on one side of the line alpha_s alpha_(s+1) -/
structure ConvexGon (o : W) (α : ZMod n → Dual ℝ W) : Prop where
  plane : ∀ t, α t o = 1
  inj : Function.Injective α
  vertices : (convexHull ℝ (Set.range α)).extremePoints ℝ = Set.range α
  sides : ∀ s, ∃ h : Dual ℝ W →ₗ[ℝ] ℝ, ∀ t, 0 ≤ h (α t) ∧ (h (α t) = 0 ↔ t = s ∨ t = s + 1)
  oneSide : ∀ s t t', t ≠ s → t ≠ s + 1 → t' ≠ s → t' ≠ s + 1 → line[ℝ, α s, α (s + 1)].SSameSide (α t) (α t')

/-- the line alpha_s alpha_(s+1) in E is the set of zeros of the vertex vs s -/
theorem Pol.line (hn : 5 ≤ n) (h : Pol vs o α) (s : ZMod n) (f : Dual ℝ W) : f ∈ line[ℝ, α s, α (s + 1)] ↔ f o = 1 ∧ f (vs s) = 0 := by
  have s1 : (1 : ZMod n) ≠ 0 := by simpa using sm hn 1 (by norm_num) (by norm_num)
  have s2 : (2 : ZMod n) ≠ 0 := by simpa using sm hn 2 (by norm_num) (by norm_num)
  have z1 := (h.zer s s).2 (.inl rfl)
  have z2 := (h.zer (s + 1) s).2 (.inr rfl)
  have z3 := (h.zer (s + 1) (s + 1)).2 (.inl rfl)
  have n1 : α s (vs (s + 1)) ≠ 0 := fun e => by
    rcases (h.zer _ _).1 e with e | e
    · exact s1 (by linear_combination -e)
    · exact s2 (by linear_combination -e)
  constructor
  · intro hf
    obtain ⟨c, rfl⟩ := _root_.mem_affineSpan_pair_iff_exists_lineMap_eq.1 hf
    rw [AffineMap.lineMap_apply_module]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h.one, z1, z2]
    exact ⟨by ring, by ring⟩
  · rintro ⟨f1, f0⟩
    refine _root_.mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨1 - f (vs (s + 1)) / α s (vs (s + 1)), ?_⟩
    rw [AffineMap.lineMap_apply_module]
    refine h.ext hn s ?_ ?_ ?_ <;> simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h.one, z1, z2, z3, f1, f0]
    · ring
    · ring
    · field_simp; ring

theorem Pol.injective (hn : 5 ≤ n) (h : Pol vs o α) : Function.Injective α := by
  intro t t' e
  have s2 : (2 : ZMod n) ≠ 0 := by simpa using sm hn 2 (by norm_num) (by norm_num)
  have a1 := (h.zer t' t).1 (by rw [← e]; exact (h.zer t t).2 (.inl rfl))
  have a2 := (h.zer t' (t - 1)).1 (by rw [← e]; exact (h.zer t (t - 1)).2 (.inr (by ring)))
  rcases a1 with a1 | a1
  · exact a1.symm
  · rcases a2 with a2 | a2
    · exact absurd (by linear_combination a2 - a1 : (2 : ZMod n) = 0) s2
    · rw [a2]; ring

/-- (eq:convex) -/
theorem Pol.convex (hn : 5 ≤ n) (h : Pol vs o α) : ConvexGon o α := by
  refine ⟨h.one, h.injective hn, ?_, fun s => ⟨LinearMap.applyₗ (vs s), fun t => ⟨h.pos t s, h.zer t s⟩⟩, fun s t t' h1 h2 h3 h4 => ?_⟩
  · refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
    rintro _ ⟨t, rfl⟩
    have hull : ∀ f ∈ convexHull ℝ (Set.range α), f o = 1 ∧ ∀ i, 0 ≤ f (vs i) := by
      intro f hf
      have cv : Convex ℝ {f : Dual ℝ W | f o = 1 ∧ ∀ i, 0 ≤ f (vs i)} := by
        rintro f ⟨f1, f2⟩ g ⟨g1, g2⟩ a b ha hb hab
        refine ⟨?_, fun i => ?_⟩
        · show a * f o + b * g o = 1
          rw [f1, g1]; linarith
        · exact add_nonneg (mul_nonneg ha (f2 i)) (mul_nonneg hb (g2 i))
      exact convexHull_min (by rintro _ ⟨t, rfl⟩; exact ⟨h.one t, h.pos t⟩) cv hf
    have t1 : t - 1 + 1 = t := by ring
    have key : ∀ f ∈ convexHull ℝ (Set.range α), ∀ g ∈ convexHull ℝ (Set.range α), ∀ a b : ℝ, 0 < a → 0 < b → a • f + b • g = α t → f = α t := by
      intro f hf g hg a b ha hb e
      have z : ∀ i, α t (vs i) = 0 → f (vs i) = 0 := by
        intro i hi
        have e' : a * f (vs i) + b * g (vs i) = 0 := by rw [← hi, ← e]; rfl
        have p1 := mul_nonneg ha.le ((hull f hf).2 i)
        have p2 := mul_nonneg hb.le ((hull g hg).2 i)
        exact (mul_eq_zero.1 (by linarith : a * f (vs i) = 0)).resolve_left ha.ne'
      have y1 := (h.zer t (t - 1)).2 (.inr t1.symm)
      have y2 := (h.zer t (t - 1 + 1)).2 (.inl t1.symm)
      exact h.ext hn (t - 1) (by rw [(hull f hf).1, h.one]) (by rw [z _ y1, y1]) (by rw [z _ y2, y2])
    rw [mem_extremePoints]
    refine ⟨subset_convexHull ℝ _ ⟨t, rfl⟩, fun f hf g hg hm => ?_⟩
    obtain ⟨a, b, ha, hb, hab, e⟩ := hm
    exact ⟨key f hf g hg a b ha hb e, key g hg f hf b a hb ha (by rw [add_comm]; exact e)⟩
  · have p1 : 0 < α t (vs s) := lt_of_le_of_ne (h.pos t s) fun e => ((h.zer t s).1 e.symm).elim h1 h2
    have p2 : 0 < α t' (vs s) := lt_of_le_of_ne (h.pos t' s) fun e => ((h.zer t' s).1 e.symm).elim h3 h4
    have z1 := (h.zer s s).2 (.inl rfl)
    refine ⟨⟨α s, left_mem_affineSpan_pair ℝ _ _, α t' - (α t' (vs s) / α t (vs s)) • (α t - α s), ?_, ?_⟩, fun m => p1.ne' ((h.line hn s _).1 m).2, fun m => p2.ne' ((h.line hn s _).1 m).2⟩
    · refine (h.line hn s _).2 ⟨?_, ?_⟩
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h.one]; ring
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, z1]; field_simp; ring
    · have e : α t' -ᵥ (α t' - (α t' (vs s) / α t (vs s)) • (α t - α s)) = (α t' (vs s) / α t (vs s)) • (α t -ᵥ α s) := by
        simp only [vsub_eq_sub, sub_sub_cancel]
      rw [e]
      exact SameRay.sameRay_nonneg_smul_right _ (div_pos p2 p1).le

end polar

section

open PT4.PapForm

open PT4.Cap (Cl E5 Kind T T_apply th ang A)

open PT4.Lnk

variable {n : ℕ} {S : Finset (Cl n)}

theorem T_Th (s : Cl n) (w : Fin 4 → ℝ) : T s (Th (1, w)) = phi s w := by
  rw [T_apply]
  simp only [phi, a, dotProduct, Fin.sum_univ_two, Th, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- the names of the vertices of the facet of the cell (t,r): v_(t-1), v_t, u_(r-1), u_r and the caps with (t,r) in the rim -/
def FacetNames (S : Finset (Cl n)) (t r : ZMod n) : Set (PT4.Lnk.Vx n S) :=
  {.inl (.inl (t - 1)), .inl (.inl t), .inl (.inr (r - 1)), .inl (.inr r)} ∪ {b | ∃ c, b = .inr c ∧ phi (t, r) (P S (.inr c)) = 0}

/-- **Lemma lem:facets.** STATEMENT IN WORDS. Let n >= 42 be prime to 5 and S an allowed set of cells (the set T of the paper). (a) For each open cell (t,r) the function phi_(t,r) is
>= 0 at all named points of P_(n,T); the points where it is 0 are v_(t-1), v_t, u_(r-1), u_r and the caps with (t,r) in the rim; and they are the vertices of a facet. (b) The points v_t, u_r and w in C are
8n + |T| different points, they span R^4, and they are exactly the vertices (extreme points) of their convex hull P_(n,T); the caps are exactly the points of the printed set C.
HAND PROOF. phi_(t,r) is >= 0 at all v_s, u_s, with zeros exactly at v_(t-1), v_t, u_(r-1), u_r; at a cap w it is negative exactly if the cell is in the hole. So at an open cell it is >= 0 at all named points. The four points
v_(t-1), v_t, u_(r-1), u_r are affinely independent: in a relation of their vectors the forms of the cells (t+1,r), (t-1,r), (t,r+1), (t,r-1) kill three of the four vectors and not the fourth. So the face has dimension 3.
(b) is the Theorem 1 of the module Library.LinkedCaps.Main (convex position, affine span, number of names); its proof is the kernel lemma of the paper.
FIDELITY. P S is the family of the named points (definition: v_i = (v_i,0), u_j = (0,v_j), the caps by the printed formulas), S is the set T with the printed residue condition `Allowed`, `Open` is "in no hole of a cap in C", `phi` is the
printed function (3.1), `IsFacet` is "a face whose affine span has dimension 3". "Form of a facet" (zero on the facet, positive at the other vertices) is the first two clauses. Nothing is left out. -/
theorem lem_facets (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) :
    (∀ t r, Open S (t, r) → (∀ b, 0 ≤ phi (t, r) (P S b)) ∧ {b | phi (t, r) (P S b) = 0} = FacetNames S t r ∧ PT4.PapForm.IsFacet (P S) (FacetNames S t r)) ∧
    (Function.Injective (P S) ∧ affineSpan ℝ (Set.range (P S)) = ⊤ ∧ (convexHull ℝ (Set.range (P S))).extremePoints ℝ = Set.range (P S) ∧
      Nat.card (PT4.Lnk.Vx n S) = 8 * n + S.card ∧ (Set.range (P S)).ncard = 8 * n + S.card ∧ Set.range (fun c => P S (.inr c)) = CapSet S) := by
  have : NeZero n := ⟨by omega⟩
  have h7 : 7 ≤ n := by omega
  obtain ⟨t1, t2, t3⟩ := theorem1 hn h5 S hS
  obtain ⟨-, u2, u3, -⟩ := theorem1_hull hn h5 S hS
  refine ⟨fun t r ho => ?_, t1.2.injective, t1.1, u2, t3, u3, ?_⟩
  · have hv := (open_iff h7 (t, r)).1 ho
    choose l l0 hl using vx_pt h7 (fun s : S => (s : Cl n))
    have m := fun b => Ker.model h7 (fun s : S => (s : Cl n)) (t, r) hv b
    have e : ∀ b, T (t, r) (vx (fun s : S => (s : Cl n)) b) = l b * phi (t, r) (P S b) := fun b => by
      rw [hl b, map_smul, smul_eq_mul]; congr 1; exact T_Th _ _
    have pos : ∀ b, 0 ≤ phi (t, r) (P S b) := fun b => by
      have := (m b).1
      rw [e] at this
      exact nonneg_of_mul_nonneg_right this (l0 b)
    have zer : ∀ b, phi (t, r) (P S b) = 0 ↔ Inc (fun s : S => (s : Cl n)) (t, r) b := fun b => by
      rw [← (m b).2, e, mul_eq_zero, or_iff_right (l0 b).ne']
    have set : {b | phi (t, r) (P S b) = 0} = FacetNames S t r := by
      ext b
      rcases b with (i | j) | c
      · show phi (t, r) (P S _) = 0 ↔ _
        rw [zer]
        show (t = i ∨ t = i + 1) ↔ _
        simp only [FacetNames, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Sum.inl.injEq, reduceCtorEq, or_false, false_and, exists_false]
        constructor
        · rintro (h | h)
          exacts [.inr h.symm, .inl (by rw [h]; ring)]
        · rintro (h | h)
          exacts [.inr (by rw [h]; ring), .inl h.symm]
      · show phi (t, r) (P S _) = 0 ↔ _
        rw [zer]
        show (r = j ∨ r = j + 1) ↔ _
        simp only [FacetNames, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or, false_and, exists_false]
        constructor
        · rintro (h | h)
          exacts [.inr h.symm, .inl (by rw [h]; ring)]
        · rintro (h | h)
          exacts [.inr (by rw [h]; ring), .inl h.symm]
      · constructor
        · exact fun h => .inr ⟨c, rfl, h⟩
        · rintro (h | ⟨c', hc', h⟩)
          · rcases h with h | h | h | h <;> cases h
          · cases hc'; exact h
    refine ⟨pos, set, ?_⟩
    rw [← set]
    refine facet_of Th (vx (fun s : S => (s : Cl n))) (P S) l l0 hl ?_ ?_ ![.inl (.inl (t - 1)), .inl (.inl t), .inl (.inr (r - 1)), .inl (.inr r)] (fun k => ?_) (fun c hc => ?_)
    · refine ⟨1, ![-Real.cos (ang t), -Real.sin (ang t), -Real.cos (ang r), -Real.sin (ang r)], ?_⟩
      have f : ∀ b, 1 + ∑ k, (![-Real.cos (ang t), -Real.sin (ang t), -Real.cos (ang r), -Real.sin (ang r)] : Fin 4 → ℝ) k * P S b k = phi (t, r) (P S b) := fun b => by
        simp only [phi, a, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      exact ⟨fun b => by rw [f]; exact pos b, by simp only [f]⟩
    · have s2 : (2 : ZMod n) ≠ 0 := by simpa using sm (by omega) 2 (by norm_num) (by norm_num)
      have s1 : (1 : ZMod n) ≠ 0 := by simpa using sm (by omega) 1 (by norm_num) (by norm_num)
      refine ⟨.inl (.inl (t + 1)), fun h => ?_⟩
      rcases (zer _).1 h with h | h
      · exact s1 (by linear_combination -h)
      · exact s2 (by linear_combination -h)
    · rw [set]
      fin_cases k <;> simp [FacetNames]
    · rw [Fin.sum_univ_four] at hc
      have hc : c 0 • PT4.Cap.VE (t - 1) + c 1 • PT4.Cap.VE t + c 2 • PT4.Cap.UE (r - 1) + c 3 • PT4.Cap.UE r = 0 := hc
      have s1 : (1 : ZMod n) ≠ 0 := by simpa using sm (by omega) 1 (by norm_num) (by norm_num)
      have s2 : (2 : ZMod n) ≠ 0 := by simpa using sm (by omega) 2 (by norm_num) (by norm_num)
      have E : ∀ s : Cl n, c 0 * T s (PT4.Cap.VE (t - 1)) + c 1 * T s (PT4.Cap.VE t) + c 2 * T s (PT4.Cap.UE (r - 1)) + c 3 * T s (PT4.Cap.UE r) = 0 := fun s => by
        have := congrArg (T s) hc
        simpa only [map_add, map_smul, smul_eq_mul, map_zero] using this
      have zv : ∀ (s : Cl n) i, (s.1 = i ∨ s.1 = i + 1) → T s (PT4.Cap.VE i) = 0 := fun s i h => (Ker.VE_sign h7 s i).2.2 h
      have zu : ∀ (s : Cl n) i, (s.2 = i ∨ s.2 = i + 1) → T s (PT4.Cap.UE i) = 0 := fun s i h => (Ker.UE_sign h7 s i).2.2 h
      have nv : ∀ (s : Cl n) i, ¬ (s.1 = i ∨ s.1 = i + 1) → T s (PT4.Cap.VE i) ≠ 0 := fun s i h e => h ((Ker.VE_sign h7 s i).2.1 e)
      have nu : ∀ (s : Cl n) i, ¬ (s.2 = i ∨ s.2 = i + 1) → T s (PT4.Cap.UE i) ≠ 0 := fun s i h e => h ((Ker.UE_sign h7 s i).2.1 e)
      have c0 : c 0 = 0 := by
        have := E (t + 1, r)
        rw [zv (t + 1, r) t (.inr rfl), zu (t + 1, r) (r - 1) (.inr (by ring)), zu (t + 1, r) r (.inl rfl), mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at this
        exact (mul_eq_zero.1 this).resolve_right (nv _ _ (by rintro (h | h); exacts [s2 (by linear_combination h), s1 (by linear_combination h)]))
      have c1 : c 1 = 0 := by
        have := E (t - 1, r)
        rw [zv (t - 1, r) (t - 1) (.inl rfl), zu (t - 1, r) (r - 1) (.inr (by ring)), zu (t - 1, r) r (.inl rfl), mul_zero, mul_zero, mul_zero, add_zero, add_zero, zero_add] at this
        exact (mul_eq_zero.1 this).resolve_right (nv _ _ (by rintro (h | h); exacts [s1 (by linear_combination -h), s2 (by linear_combination -h)]))
      have c2 : c 2 = 0 := by
        have := E (t, r + 1)
        rw [zv (t, r + 1) (t - 1) (.inr (by ring)), zv (t, r + 1) t (.inl rfl), zu (t, r + 1) r (.inr rfl), mul_zero, mul_zero, mul_zero, zero_add, zero_add, add_zero] at this
        exact (mul_eq_zero.1 this).resolve_right (nu _ _ (by rintro (h | h); exacts [s2 (by linear_combination h), s1 (by linear_combination h)]))
      have c3 : c 3 = 0 := by
        have := E (t, r - 1)
        rw [zv (t, r - 1) (t - 1) (.inr (by ring)), zv (t, r - 1) t (.inl rfl), zu (t, r - 1) (r - 1) (.inl rfl), mul_zero, mul_zero, mul_zero, zero_add, zero_add, zero_add] at this
        exact (mul_eq_zero.1 this).resolve_right (nu _ _ (by rintro (h | h); exacts [s1 (by linear_combination -h), s2 (by linear_combination -h)]))
      intro k
      fin_cases k
      exacts [c0, c1, c2, c3]
  · ext w
    rw [capSet_iff]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

/-- **Lemma lem:planes.** STATEMENT IN WORDS. For every family q that has the face lattice of P_(n,T) (every polytope Q with an isomorphism), the spans V of the vertices v_t and U of the vertices u_r of Q in R^5 have
dimension 3. HAND PROOF. It is a part of the `PT4.PapForm.lemma_4_2` (pairs of dominoes in each row and column, as in the paper).
FIDELITY. The vertex x of Q is the vector (1,x) of R x R^4; names go through the isomorphism sigma. -/
theorem lem_planes (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : PT4.Lnk.Vx n S ≃ κ) (hσ : PU6.IsCombIso (P S) q σ) :
    finrank ℝ (VV (S := S) fun b => (1, q (σ b))) = 3 ∧ finrank ℝ (UU (S := S) fun b => (1, q (σ b))) = 3 := by
  obtain ⟨-, -, -, -, -, -, h1, h2, -⟩ := lemma_4_2 hn h5 hS q σ hσ
  exact ⟨h1, h2⟩

/-- **Lemma lem:centre.** STATEMENT IN WORDS. Let psi_(t,r) be the forms of the facets of Q for the open cells (any choice of them). V meet U is a line span(o), V + U = R^5, and there are positive factors c_(t,r) and linear
forms alpha_t on V, beta_r on U with alpha_t(o) = beta_r(o) = 1 such that for all open cells the form c_(t,r) psi_(t,r) restricts to alpha_t on V and to beta_r on U.
HAND PROOF. The restriction of psi_(t,r) to V is 0 at v_(t-1), v_t and positive at the other v_s, so up to a positive factor it does not depend on r; the same for U. V meet U is a line with a vector o where all psi are positive (lemma `centre`). Divide each psi by its value at o.
FIDELITY. `CellForms` says that psi_s is 0 at the vertices of the facet of the open cell s and positive at all other vertices of Q; `Centre42` is (eq:restrict) with alpha_t(o) = beta_r(o) = 1. The `lemma_4_2` gives one system of forms; here the forms are given and only positive factors are chosen, as printed. The scaled forms are again
forms of the facets. That Q is a polytope is not needed. -/
theorem lem_centre (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : PT4.Lnk.Vx n S ≃ κ) (_hσ : PU6.IsCombIso (P S) q σ)
    (ψ : Cl n → Dual ℝ R5) (hψ : CellForms S (fun b => (1, q (σ b))) ψ) :
    ∃ (o : R5) (c : Cl n → ℝ) (α : ZMod n → Dual ℝ (VV (S := S) fun b => (1, q (σ b)))) (β : ZMod n → Dual ℝ (UU (S := S) fun b => (1, q (σ b)))),
      VV (S := S) (fun b => (1, q (σ b))) ⊓ UU (S := S) (fun b => (1, q (σ b))) = Submodule.span ℝ {o} ∧ o ≠ 0 ∧
      VV (S := S) (fun b => (1, q (σ b))) ⊔ UU (S := S) (fun b => (1, q (σ b))) = ⊤ ∧
      (∀ s, 0 < c s) ∧ CellForms S (fun b => (1, q (σ b))) (fun s => c s • ψ s) ∧ Centre42 S (fun b => (1, q (σ b))) (fun s => c s • ψ s) o α β := by
  classical
  have : NeZero n := ⟨by omega⟩
  have h10 : 10 ≤ n := by omega
  have h7 : 7 ≤ n := by omega
  have hd : finrank ℝ R5 = 5 := by simp [R5]
  have H := (cellForms_iff h7 _ _).1 hψ
  obtain ⟨S1, S2⟩ := sides hn (unit5 h5) _ (good_of_allowed hS) _ ψ H
  have pU := planes h10 hd S1
  have pV := planes h10 hd S2
  obtain ⟨o, o1, o2, o3, sum⟩ := centre h10 hd S1 S2 pU pV
  have cok : ∀ t, ∃ r, Valid (fun s : S => (s : Cl n)) (t, r) := fun t => by obtain ⟨j, hj, _⟩ := S1.dom1 t; exact ⟨_, hj.2.2.1⟩
  have rok : ∀ r, ∃ t, Valid (fun s : S => (s : Cl n)) (t, r) := fun r => by obtain ⟨j, hj, _⟩ := S2.dom1 r; exact ⟨_, hj.2.2.1⟩
  choose ρ hρ using cok
  choose τ hτ using rok
  have cV : ∀ t r, Valid (fun s : S => (s : Cl n)) (t, r) → ∀ y ∈ VV (S := S) fun b => (1, q (σ b)), (ψ (t, r) o)⁻¹ * ψ (t, r) y = (ψ (t, ρ t) o)⁻¹ * ψ (t, ρ t) y := by
    intro t r h y hy
    have a := PT4.Cap.col_prop S1.fv pV o1 t r (ρ t) h (hρ t) hy
    have b := (o3 _ _ (hρ t)).ne'
    have c := (o3 _ _ h).ne'
    field_simp; linarith
  have cU : ∀ t r, Valid (fun s : S => (s : Cl n)) (t, r) → ∀ y ∈ UU (S := S) fun b => (1, q (σ b)), (ψ (t, r) o)⁻¹ * ψ (t, r) y = (ψ (τ r, r) o)⁻¹ * ψ (τ r, r) y := by
    intro t r h y hy
    have a : ψ (t, r) y * ψ (τ r, r) o = ψ (τ r, r) y * ψ (t, r) o :=
      PT4.Cap.col_prop (F := fun r t => ψ (t, r)) (ok := fun r t => Valid (fun s : S => (s : Cl n)) (t, r)) S2.fv pU o2 r t (τ r) h (hτ r) hy
    have b := (o3 _ _ (hτ r)).ne'
    have c := (o3 _ _ h).ne'
    field_simp; linarith
  have o0 : o ≠ 0 := by
    rintro rfl
    have := o3 0 (ρ 0) (hρ 0)
    rw [map_zero] at this
    exact lt_irrefl _ this
  have top : VV (S := S) (fun b => (1, q (σ b))) ⊔ UU (S := S) (fun b => (1, q (σ b))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, z, hz, e⟩ := sum x
    rw [e]
    exact Submodule.add_mem_sup hy hz
  have dV : finrank ℝ (VV (S := S) fun b => (1, q (σ b))) = 3 := dim3 h10 S1 pV
  have dU : finrank ℝ (UU (S := S) fun b => (1, q (σ b))) = 3 := dim3 h10 S2 pU
  -- the factor of a cell: 1 / psi(o) at a valid cell, 1 at the other cells
  let c : Cl n → ℝ := fun s => if Valid (fun s : S => (s : Cl n)) s then (ψ s o)⁻¹ else 1
  have cv : ∀ s, Valid (fun s : S => (s : Cl n)) s → c s = (ψ s o)⁻¹ := fun s h => ite_eq_left h
  refine ⟨o, c, fun t => ((ψ (t, ρ t) o)⁻¹ • ψ (t, ρ t)) ∘ₗ Submodule.subtype _, fun r => ((ψ (τ r, r) o)⁻¹ • ψ (τ r, r)) ∘ₗ Submodule.subtype _, ?_, o0, top, fun s => ?_, ?_,
    ⟨o1, o2, fun t => inv_mul_cancel₀ (o3 _ _ (hρ t)).ne', fun r => inv_mul_cancel₀ (o3 _ _ (hτ r)).ne', fun t r h => ?_, fun t r h => ?_⟩⟩
  · symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨o1, o2⟩
    · have := Submodule.finrank_sup_add_finrank_inf_eq (VV (S := S) fun b => (1, q (σ b))) (UU (S := S) fun b => (1, q (σ b)))
      rw [top, finrank_top, dV, dU, hd] at this
      rw [finrank_span_singleton o0]
      omega
  · by_cases h : Valid (fun s : S => (s : Cl n)) s
    · rw [cv s h]; exact inv_pos.2 (o3 s.1 s.2 h)
    · show 0 < (if _ then _ else _ : ℝ); rw [ite_eq_right h]; exact one_pos
  · refine (cellForms_iff h7 _ _).2 fun s hs b => ?_
    have p : 0 < c s := by rw [cv s hs]; exact inv_pos.2 (o3 s.1 s.2 hs)
    obtain ⟨h1, h2⟩ := H s hs b
    exact ⟨mul_nonneg p.le h1, by rw [← h2]; exact mul_eq_zero.trans (or_iff_right p.ne')⟩
  · have hv := (open_iff h7 _).1 h
    ext y
    show c (t, r) * ψ (t, r) y = _
    rw [cv _ hv]
    exact cV t r hv y y.2
  · have hv := (open_iff h7 _).1 h
    ext y
    show c (t, r) * ψ (t, r) y = _
    rw [cv _ hv]
    exact cU t r hv y y.2

/-- the level A(t - i) is cos(th/2) (1 - a_t . v_i) -/
theorem A_dot [NeZero n] (hn : 7 ≤ n) (t i : ZMod n) : A (t - i) = Real.cos (th n / 2) * (1 - ((a t 0) * (v i 0) + (a t 1) * (v i 1))) := by
  have hC2 := (PT4.Cap.level_pos hn).2.2.2.2.ne'
  obtain ⟨m, hm⟩ := PT4.Cap.Level.ang_sub t i
  have e : Real.cos (ang (t - i) - th n / 2) = Real.cos (ang t) * Real.cos (ang i + th n / 2) + Real.sin (ang t) * Real.sin (ang i + th n / 2) := by
    rw [← Real.cos_sub, hm, show ang t - ang i + m * (2 * Real.pi) - th n / 2 = ang t - (ang i + th n / 2) + m * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
  rw [A, e]
  simp only [a, v, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp

/-- one factor: levels s_i A(t-i) with s_i > 0 give the affine bijection -/
theorem side_regular [NeZero n] (hn : 42 ≤ n) {W : Type} [AddCommGroup W] [Module ℝ W] {vs : ZMod n → W} {o : W} {α : ZMod n → Dual ℝ W} (h : Pol vs o α)
    (lev : ∀ i, ∃ s : ℝ, 0 < s ∧ ∀ t, α t (vs i) = s * A (t - i)) :
    ∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ W, Function.Injective γ ∧ Set.range γ = {f | f o = 1} ∧ ∀ t, γ (a t 0, a t 1) = α t := by
  have h7 : 7 ≤ n := by omega
  have hC := (PT4.Cap.level_pos h7).2.2.2.2
  obtain ⟨s, s0, hs⟩ := lev 0
  obtain ⟨s', s0', hs'⟩ := lev (0 + 1)
  -- the determinant of v_0, v_1
  have det : v (0 : ZMod n) 0 * v (0 + 1 : ZMod n) 1 - v (0 : ZMod n) 1 * v (0 + 1 : ZMod n) 0 ≠ 0 := by
    have c1 := PT4.Cap.Ker.cos_add' (0 : ZMod n) 1
    have c2 := PT4.Cap.Ker.sin_add' (0 : ZMod n) 1
    rw [Int.cast_one] at c1 c2
    have a0 : ang (0 : ZMod n) = 0 := by simp [ang]
    rw [a0] at c1 c2
    have e1 : Real.cos (ang (0 + 1 : ZMod n) + th n / 2) = Real.cos (th n + th n / 2) := by rw [Real.cos_add, c1, c2, Real.cos_add (th n)]; simp only [zero_add, one_mul, Int.cast_one]
    have e2 : Real.sin (ang (0 + 1 : ZMod n) + th n / 2) = Real.sin (th n + th n / 2) := by rw [Real.sin_add, c1, c2, Real.sin_add (th n)]; simp only [zero_add, one_mul, Int.cast_one]
    have sp : 0 < Real.sin (th n) := Real.sin_pos_of_pos_of_lt_pi PT4.Cap.Ker.th_pos (PT4.Cap.Ker.th_lt (by omega))
    have e3 : v (0 : ZMod n) 0 * v (0 + 1 : ZMod n) 1 - v (0 : ZMod n) 1 * v (0 + 1 : ZMod n) 0 = Real.sin (th n) / Real.cos (th n / 2) ^ 2 := by
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e1, e2, a0, zero_add]
      have : Real.sin (th n) = Real.sin (th n + th n / 2) * Real.cos (th n / 2) - Real.cos (th n + th n / 2) * Real.sin (th n / 2) := by rw [← Real.sin_sub]; congr 1; ring
      rw [this]; field_simp
    rw [e3]
    positivity
  obtain ⟨γ, g1, g2, g3⟩ := h.frame (by omega) (s * Real.cos (th n / 2), s' * Real.cos (th n / 2)) (-(s * Real.cos (th n / 2) * v (0 : ZMod n) 0), -(s' * Real.cos (th n / 2) * v (0 + 1 : ZMod n) 0))
    (-(s * Real.cos (th n / 2) * v (0 : ZMod n) 1), -(s' * Real.cos (th n / 2) * v (0 + 1 : ZMod n) 1)) (by
      have e : -(s * Real.cos (th n / 2) * v (0 : ZMod n) 0) * -(s' * Real.cos (th n / 2) * v (0 + 1 : ZMod n) 1) - -(s' * Real.cos (th n / 2) * v (0 + 1 : ZMod n) 0) * -(s * Real.cos (th n / 2) * v (0 : ZMod n) 1)
          = s * s' * Real.cos (th n / 2) ^ 2 * (v (0 : ZMod n) 0 * v (0 + 1 : ZMod n) 1 - v (0 : ZMod n) 1 * v (0 + 1 : ZMod n) 0) := by ring
      show -(s * Real.cos (th n / 2) * v (0 : ZMod n) 0) * -(s' * Real.cos (th n / 2) * v (0 + 1 : ZMod n) 1) - -(s' * Real.cos (th n / 2) * v (0 + 1 : ZMod n) 0) * -(s * Real.cos (th n / 2) * v (0 : ZMod n) 1) ≠ 0
      rw [e]
      exact mul_ne_zero (by positivity) det)
  refine ⟨γ, g1, g2, fun t => ?_⟩
  obtain ⟨k0, k1, k2⟩ := g3 (a t 0, a t 1)
  refine h.ext (by omega) 0 (by rw [k0, h.one]) ?_ ?_
  · rw [k1, hs t, A_dot h7]; ring
  · rw [k2, hs' t, A_dot h7]; ring

/-- the restrictions of the forms to V are a polar polygon -/
theorem pol_of (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : PT4.Lnk.Vx n S ≃ κ) (hσ : PU6.IsCombIso (P S) q σ)
    (ψ : Cl n → Dual ℝ R5) (hψ : CellForms S (fun b => (1, q (σ b))) ψ) (o : R5) (α : ZMod n → Dual ℝ (VV (S := S) fun b => (1, q (σ b)))) (β : ZMod n → Dual ℝ (UU (S := S) fun b => (1, q (σ b))))
    (hc : Centre42 S (fun b => (1, q (σ b))) ψ o α β) :
    (Pol (fun i => (⟨(1, q (σ (.inl (.inl i)))), Submodule.subset_span ⟨i, rfl⟩⟩ : VV (S := S) fun b => (1, q (σ b)))) ⟨o, hc.oV⟩ α ∧
      ∀ i, ∃ s : ℝ, 0 < s ∧ ∀ t, α t ⟨(1, q (σ (.inl (.inl i)))), Submodule.subset_span ⟨i, rfl⟩⟩ = s * A (t - i)) ∧
    Pol (fun i => (⟨(1, q (σ (.inl (.inr i)))), Submodule.subset_span ⟨i, rfl⟩⟩ : UU (S := S) fun b => (1, q (σ b)))) ⟨o, hc.oU⟩ β ∧
      ∀ i, ∃ s : ℝ, 0 < s ∧ ∀ r, β r ⟨(1, q (σ (.inl (.inr i)))), Submodule.subset_span ⟨i, rfl⟩⟩ = s * A (r - i) := by
  have : NeZero n := ⟨by omega⟩
  have h10 : 10 ≤ n := by omega
  have h7 : 7 ≤ n := by omega
  have hd : finrank ℝ R5 = 5 := by simp [R5]
  obtain ⟨dV, dU⟩ := lem_planes hn h5 hS q σ hσ
  have H := (cellForms_iff h7 _ _).1 hψ
  obtain ⟨S1, S2⟩ := sides hn (unit5 h5) _ (good_of_allowed hS) _ ψ H
  have pU := planes h10 hd S1
  have pV := planes h10 hd S2
  obtain ⟨-, -, -, -, sum⟩ := centre h10 hd S1 S2 pU pV
  have ra : ∀ t r, Valid (fun s : S => (s : Cl n)) (t, r) → ∀ y : VV (S := S) fun b => (1, q (σ b)), ψ (t, r) y = α t y := fun t r h y => by
    rw [← hc.ra t r ((open_iff h7 _).2 h)]; rfl
  have rb : ∀ t r, Valid (fun s : S => (s : Cl n)) (t, r) → ∀ y : UU (S := S) fun b => (1, q (σ b)), ψ (t, r) y = β r y := fun t r h y => by
    rw [← hc.rb t r ((open_iff h7 _).2 h)]; rfl
  have cok : ∀ t, ∃ r, Valid (fun s : S => (s : Cl n)) (t, r) := fun t => by obtain ⟨j, hj, _⟩ := S1.dom1 t; exact ⟨_, hj.2.2.1⟩
  have rok : ∀ r, ∃ t, Valid (fun s : S => (s : Cl n)) (t, r) := fun r => by obtain ⟨j, hj, _⟩ := S2.dom1 r; exact ⟨_, hj.2.2.1⟩
  have o1 : ∀ t r, Valid (fun s : S => (s : Cl n)) (t, r) → ψ (t, r) o = 1 := fun t r h => (ra t r h ⟨o, hc.oV⟩).trans (hc.a1 t)
  have l1 := levels h10 hd S1 S2 pU pV o hc.oV hc.oU (fun t r h => by rw [o1 t r h]; exact one_pos) sum
  have l2 := levels h10 hd S2 S1 pV pU o hc.oU hc.oV (fun r t h => by show 0 < ψ (t, r) o; rw [o1 t r h]; exact one_pos)
    (fun y => by obtain ⟨y1, h1, y2, h2, e⟩ := sum y; exact ⟨y2, h2, y1, h1, by rw [e, add_comm]⟩)
  refine ⟨⟨⟨dV, hc.a1, fun t i => ?_, fun t i => ?_⟩, fun i => ?_⟩, ⟨dU, hc.b1, fun r i => ?_, fun r i => ?_⟩, fun i => ?_⟩
  · obtain ⟨r, hr⟩ := cok t
    rw [← ra t r hr]; exact (S1.fv t r hr i).1
  · obtain ⟨r, hr⟩ := cok t
    rw [← ra t r hr]; exact (S1.fv t r hr i).2
  · obtain ⟨s, s0, hs⟩ := l1 i
    refine ⟨s, s0, fun t => ?_⟩
    obtain ⟨r, hr⟩ := cok t
    rw [← ra t r hr]
    exact (hs t r hr).trans (by rw [o1 t r hr, one_mul])
  · obtain ⟨t, ht⟩ := rok r
    rw [← rb t r ht]; exact (S2.fv r t ht i).1
  · obtain ⟨t, ht⟩ := rok r
    rw [← rb t r ht]; exact (S2.fv r t ht i).2
  · obtain ⟨s, s0, hs⟩ := l2 i
    refine ⟨s, s0, fun r => ?_⟩
    obtain ⟨t, ht⟩ := rok r
    rw [← rb t r ht]
    exact (hs r t ht).trans (by show ψ (t, r) o * _ = _; rw [o1 t r ht, one_mul])

/-- **Lemma lem:regular.** STATEMENT IN WORDS. Let Q be a polytope with the face lattice of P_(n,T), with the forms psi, the vector o and the forms alpha_t, beta_r of Lemma lem:centre. There is an affine bijection from R^2 to the plane E_V = {f in V* : f(o) = 1} that maps
a_t = (cos t theta, sin t theta) to alpha_t for all t, and one from R^2 to E_U that maps a_r to beta_r for all r.
HAND PROOF. By the theorem `levels` (parallel chords and convexity force the regular polygon) alpha_t(v_i) = s_i (1 - a_t . v_i) with s_i > 0. The vectors o, v_0, v_1 are a basis of V. For p in R^2 let gamma(p) be the form with the values 1, s_0 (1 - p . v_0), s_1 (1 - p . v_1) at this basis.
gamma is affine, gamma(a_t) = alpha_t, and it is a bijection onto E_V because v_0, v_1 are independent points of R^2: their determinant is sin(theta)/cos(theta/2)^2.
FIDELITY. The points a_t are the `PT4.Lnk.a`; "affine bijection R^2 -> E_V" is an affine map to V* that is injective with the image E_V. The statement holds for every choice of psi, o, alpha, beta as in Lemma lem:centre. -/
theorem lem_regular (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : PT4.Lnk.Vx n S ≃ κ) (hσ : PU6.IsCombIso (P S) q σ)
    (ψ : Cl n → Dual ℝ R5) (hψ : CellForms S (fun b => (1, q (σ b))) ψ) (o : R5) (α : ZMod n → Dual ℝ (VV (S := S) fun b => (1, q (σ b)))) (β : ZMod n → Dual ℝ (UU (S := S) fun b => (1, q (σ b))))
    (hc : Centre42 S (fun b => (1, q (σ b))) ψ o α β) :
    (∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (VV (S := S) fun b => (1, q (σ b))), Function.Injective γ ∧ Set.range γ = {f | f ⟨o, hc.oV⟩ = 1} ∧ ∀ t, γ (a t 0, a t 1) = α t) ∧
    ∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (UU (S := S) fun b => (1, q (σ b))), Function.Injective γ ∧ Set.range γ = {f | f ⟨o, hc.oU⟩ = 1} ∧ ∀ r, γ (a r 0, a r 1) = β r := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨⟨P1, L1⟩, P2, L2⟩ := pol_of hn h5 hS q σ hσ ψ hψ o α β hc
  exact ⟨side_regular hn P1 L1, side_regular hn P2 L2⟩

end

end PaperU
