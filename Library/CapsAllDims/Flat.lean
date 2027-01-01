/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Pair

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. E is a real vector space (of finite dimension where this is needed) with vectors V_i, U_j (i, j in Z/n), linear forms F_(t,r) and valid cells ok, with the conditions Side: the valid forms are >= 0 at all V_i and U_j, F_(t,r)(V_i) = 0 exactly for t = i or t = i+1, F_(t,r)(U_j) = 0 exactly for r = j or r = j+1, and each row has three domino caps at pairwise distance at least 3. The dimension of E is not assumed to be 5. Instead a subspace Z(t,r) is given for each cell; Sp4 says that for valid cells dim Z(t,r) <= 4, that Z(t,r) contains the V_i and U_j on which F_(t,r) is 0, and that the vertex W of each of the three domino caps of a row lies in Z(t,r) for each valid cell with F_(t,r)(W) = 0 (DomZ).

1. span4. Four independent vectors in a space of dimension at most 4 are a basis of it.

2. comb4. Let (i,r) and (i+1,r) be valid, W in Z(i,r) and F_(i+1,r)(W) = 0. The vectors V_(i-1), V_i, U_(r-1), U_r are independent (ind5) and lie in Z(i,r), so W is a combination of them. F_(i+1,r) is 0 at the last three and > 0 at V_(i-1), so the coefficient of V_(i-1) is 0.

3. capV4. Assume that U_(j-2), U_(j-1), U_j, U_(j+1) are independent, and let W be the vertex of a domino cap (i,j). By comb4 in the rows j+1 and j-1, W = a V_i + b U_j + c U_(j+1) = a' V_i + b' U_(j-2) + c' U_(j-1). If a = a', independence gives b = c = 0, so W = a V_i. The form of (i-1,j) is 0 at W and > 0 at V_i, so a = 0 and W = 0. Then a valid form of the row j+2 is 0 at W, against the list of the zeros of W. So a is not a', and V_i is a combination of the four vectors U.

4. dep4. The four vectors U_(j-2), ..., U_(j+1) are dependent. If not, the three domino caps of the row j give V_(i1), V_(i2), V_(i3) as combinations of the four, with last coefficients d1, d2, d3. The forms of the cells (i,j-1) and (i',j-1) are 0 at U_(j-2), U_(j-1) and > 0 at U_j, U_(j+1); each is 0 at its own V and > 0 at the other one. This gives d d' < 0 for each pair (lemma two). Three real numbers cannot have pairwise opposite signs (lemma three).

5. next4, planes4. In a dependence of the four vectors the coefficient of U_(j+1) is not 0, because three neighbours are independent (ind3). So U_(j+1) is a combination of the three before it. By induction each U_k is a combination of U_(j-1), U_j, U_(j+1).

6. dim3. So the span of all U is the span of the three independent vectors U_(-1), U_0, U_1, and its dimension is 3.

7. ne0. Let y be in both spans and let one valid form be 0 at y. By Centre.one_sign the sign of the valid forms at y is the same for all valid cells, so all are 0 at y, and Centre.zero gives y = 0.

8. ind4. If a V_(t-1) + b V_t + c U_(r-1) + d U_r = 0 for a valid (t,r), then a V_(t-1) + b V_t lies in both spans and F_(t,r) is 0 at it. By ne0 it is 0, and ind3 gives a = b = c = d = 0.

9. in_sup. So V_(t-1), V_t, U_(r-1), U_r is a basis of Z(t,r), and each vector of Z(t,r) is a combination of them.

10. meet. The two spans have a common vector that is not 0. Suppose not. Take a domino cap (i,j) with vertex W. By comb4, W = a V_i + b U_j + c U_(j+1). As W lies in Z(i-1,j), in_sup gives W = a' V_(i-2) + b' V_(i-1) + c' U_(j-1) + d' U_j. The difference of the V-parts lies in both spans, so it is 0, and ind3 gives a = 0 and c = 0. So W = b U_j. The form of (i,j-1) is 0 at W and > 0 at U_j, so b = 0 and W = 0, which is impossible as in 3.

11. dim5. The dimensions of the sum and of the meet of the spans add to 3 + 3 = 6. The meet is not 0, so the sum has dimension at most 5. A domino cap gives five independent vectors V_(i-1), V_i, V_(i+1), U_0, U_1 in the sum (ind5), so the dimension is 5.

12. spaces. For the actual table of a pair of n-gons with the eight families of forced caps, the domino caps of the classes 0, 5, 10 (kind D) lie in the row j in the columns 3j, 3j+5, 3j+10, which are at distance at least 3 for n >= 55. For the columns, the classes 18, 23, 28 (kind D') are used, and 3 must be a unit modulo n (col'). So Sp4 holds for both factors.

13. pair_span. By Pair.gsides the conditions Side hold for both factors. By 5 both have the three-term condition. Each cap vector lies in Z(s) for a cell s of its rim, so it lies in the sum of the two spans by in_sup. So the span of all vectors is the sum of the two spans, of dimension 5 by dim5.

=== STATEMENTS
* dim3 : Let n >= 10, let V, U, F, ok satisfy Side in a real vector space E, and let each U_k be a real combination of U_(j-1), U_j, U_(j+1) for every j. Then the linear span of all U_k has dimension 3. (E need not have finite dimension.)
  Reader verdict: FAITHFUL
* ne0 : Let n >= 10, let Side hold for (V, U, F, ok) and for the exchanged data, and let the three-term condition hold for U and for V. If y lies in the span of V and in the span of U, (t,r) is a valid cell and F_(t,r)(y) = 0, then y = 0.
  Reader verdict: FAITHFUL
* pair_span : Let n >= 55, let 3 be a unit in Z/n, let E be a real vector space of finite dimension, let x be a family of vectors of E with the labels of one pair: two n-gons (i and j in Z/n) and the eight families of n forced caps. For each cell s = (t,r) let F_s be a linear form on E and Z_s a subspace of E. Assume for each cell s that lies in the rim of a forced cap: F_s >= 0 at every x_a, and F_s(x_a) = 0 exactly when the label a is on the cell s in the table; dim Z_s <= 4; and Z_s contains x_a for every label a on the cell s. Then the linear span of all x_a has dimension 5.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap PT4.Cap.Comb PT4.Cap.Ker PT4.Cap.Pl

namespace Flat

section
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {V U : ZMod n → E} {F : ZMod n → ZMod n → Dual ℝ E} {ok : ZMod n → ZMod n → Prop} {Z : ZMod n → ZMod n → Submodule ℝ E}

/-- a domino cap whose vertex lies in the spaces of its cells -/
def DomZ (F : ZMod n → ZMod n → Dual ℝ E) (ok : ZMod n → ZMod n → Prop) (Z : ZMod n → ZMod n → Submodule ℝ E) (i j : ZMod n) : Prop :=
  (ok (i - 1) j ∧ ok (i + 2) j ∧ ok i (j + 1) ∧ ok (i + 1) (j + 1) ∧ ok i (j - 1) ∧ ok (i + 1) (j - 1)) ∧
  ∃ W : E, (∀ t r, ok t r → 0 ≤ F t r W ∧
    (F t r W = 0 ↔ (r = j ∧ (t = i - 1 ∨ t = i + 2)) ∨ ((r = j + 1 ∨ r = j - 1) ∧ (t = i ∨ t = i + 1)))) ∧ ∀ t r, ok t r → F t r W = 0 → W ∈ Z t r

/-- the spaces of the cells have dimension at most 4 and contain the vectors on the cells -/
structure Sp4 (V U : ZMod n → E) (F : ZMod n → ZMod n → Dual ℝ E) (ok : ZMod n → ZMod n → Prop) (Z : ZMod n → ZMod n → Submodule ℝ E) : Prop where
  dim : ∀ t r, ok t r → finrank ℝ (Z t r) ≤ 4
  mv : ∀ t r, ok t r → ∀ i, (t = i ∨ t = i + 1) → V i ∈ Z t r
  mu : ∀ t r, ok t r → ∀ j, (r = j ∨ r = j + 1) → U j ∈ Z t r
  dom3 : ∀ j, ∃ i₁ i₂ i₃, Far i₁ i₂ ∧ Far i₁ i₃ ∧ Far i₂ i₃ ∧ DomZ F ok Z i₁ j ∧ DomZ F ok Z i₂ j ∧ DomZ F ok Z i₃ j

/-- four independent vectors of a space of dimension at most 4 span it -/
theorem span4 [FiniteDimensional ℝ E] {S : Submodule ℝ E} (hS : finrank ℝ S ≤ 4) {a b c d : E} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hi : ∀ p q r s : ℝ, p • a + q • b + r • c + s • d = 0 → p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0) {W : E} (hW : W ∈ S) : ∃ p q r s : ℝ, W = p • a + q • b + r • c + s • d := by
  have li : LinearIndependent ℝ ![a, b, c, d] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_four] at hg
    obtain ⟨a0, a1, a2, a3⟩ := hi _ _ _ _ hg
    intro k
    fin_cases k
    · exact a0
    · exact a1
    · exact a2
    · exact a3
  have le : Submodule.span ℝ (Set.range ![a, b, c, d]) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have e := Submodule.eq_of_le_of_finrank_le le (by rw [finrank_span_eq_card li]; simpa using hS)
  rw [← e] at hW
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hW
  rw [Fin.sum_univ_four] at hg
  exact ⟨g 0, g 1, g 2, g 3, hg.symm⟩

/-- a vector of the space of the cell (i,r) that the form of (i+1,r) kills is a combination of the three common vertices -/
theorem comb4 [FiniteDimensional ℝ E] (hn : 10 ≤ n) (h : Side V U F ok) (z : Sp4 V U F ok Z) (i r : ZMod n) (o1 : ok i r) (o2 : ok (i + 1) r) (W : E)
    (w1 : W ∈ Z i r) (w2 : F (i + 1) r W = 0) : ∃ a b c : ℝ, W = a • V i + b • U (r - 1) + c • U r := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  obtain ⟨a, b, c, d, q⟩ := span4 (z.dim i r o1) (z.mv i r o1 (i - 1) (.inr (by ring))) (z.mv i r o1 i (.inl rfl)) (z.mu i r o1 (r - 1) (.inr (by ring))) (z.mu i r o1 r (.inl rfl))
    (fun p q s u e => by
      obtain ⟨a0, a1, _, a3, a4⟩ := ind5 hn h i r o1 o2 (a := p) (b := q) (c := 0) (d := s) (e := u) (by rw [← e]; module)
      exact ⟨a0, a1, a3, a4⟩) w1
  have ha : a = 0 := by
    have e1 := congrArg (F (i + 1) r) q
    simp only [map_add, map_smul, smul_eq_mul] at e1
    rw [w2, v0 h o2 (i := i) (.inr rfl), u0 h o2 (j := r - 1) (.inr (by ring)), u0 h o2 (j := r) (.inl rfl)] at e1
    have p1 := vp h o2 (i := i - 1) (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))
    have : a * F (i + 1) r (V (i - 1)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right p1.ne'
  exact ⟨b, c, d, by rw [q, ha]; module⟩

/-- if U(j-2), .., U(j+1) are independent, then V i is in their span for each domino D(i,j) -/
theorem capV4 [FiniteDimensional ℝ E] (hn : 10 ≤ n) (h : Side V U F ok) (z : Sp4 V U F ok Z) (j : ZMod n)
    (H : ∀ a b c d : ℝ, a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) (i : ZMod n) (D : DomZ F ok Z i j) :
    ∃ a b c d : ℝ, V i = a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  have n3 := nz3 hn
  obtain ⟨⟨o1, _, o3, o4, o5, o6⟩, W, hW, hz⟩ := D
  obtain ⟨a, b, c, q⟩ := comb4 hn h z i (j + 1) o3 o4 W (hz _ _ o3 ((hW _ _ o3).2.2 (.inr ⟨.inl rfl, .inl rfl⟩))) ((hW _ _ o4).2.2 (.inr ⟨.inl rfl, .inr rfl⟩))
  obtain ⟨a', b', c', q'⟩ := comb4 hn h z i (j - 1) o5 o6 W (hz _ _ o5 ((hW _ _ o5).2.2 (.inr ⟨.inr rfl, .inl rfl⟩))) ((hW _ _ o6).2.2 (.inr ⟨.inr rfl, .inr rfl⟩))
  rw [show j + 1 - 1 = j by ring] at q
  rw [show j - 1 - 1 = j - 2 by ring] at q'
  by_cases haa : a = a'
  · exfalso
    have z' : (-b') • U (j - 2) + (-c') • U (j - 1) + b • U j + c • U (j + 1) = 0 := by
      have : a • V i + b • U j + c • U (j + 1) = a • V i + b' • U (j - 2) + c' • U (j - 1) := by rw [← q, q', haa]
      linear_combination (norm := module) this
    obtain ⟨_, _, hb, hc⟩ := H _ _ _ _ z'
    have q2 : W = a • V i := by rw [q, hb, hc]; simp
    have e1 := (hW _ _ o1).2.2 (.inl ⟨rfl, .inl rfl⟩)
    rw [q2, map_smul, smul_eq_mul] at e1
    have p1 := vp h o1 (i := i) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))
    have ha : a = 0 := (mul_eq_zero.1 e1).resolve_right p1.ne'
    have q3 : W = 0 := by rw [q2, ha, zero_smul]
    obtain ⟨t, ht⟩ := row h (j + 2)
    have e2 : F t (j + 2) W = 0 := by rw [q3, map_zero]
    rcases (hW _ _ ht).2.1 e2 with ⟨x, _⟩ | ⟨x | x, _⟩
    · exact n2 (by linear_combination x)
    · exact n1 (by linear_combination x)
    · exact n3 (by linear_combination x)
  · have hne : a - a' ≠ 0 := sub_ne_zero.2 haa
    have z' : (a - a') • V i = b' • U (j - 2) + c' • U (j - 1) + (-b) • U j + (-c) • U (j + 1) := by
      have : a • V i + b • U j + c • U (j + 1) = a' • V i + b' • U (j - 2) + c' • U (j - 1) := by rw [← q, q']
      linear_combination (norm := module) this
    refine ⟨(a - a')⁻¹ * b', (a - a')⁻¹ * c', (a - a')⁻¹ * (-b), (a - a')⁻¹ * (-c), ?_⟩
    calc V i = (a - a')⁻¹ • ((a - a') • V i) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = _ := by rw [z']; simp only [smul_add, smul_smul]

/-- the claim of Step 2 -/
theorem dep4 [FiniteDimensional ℝ E] (hn : 10 ≤ n) (h : Side V U F ok) (z : Sp4 V U F ok Z) (j : ZMod n) :
    ¬ ∀ a b c d : ℝ, a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro H
  obtain ⟨i₁, i₂, i₃, f12, f13, f23, D1, D2, D3⟩ := z.dom3 j
  have pair : ∀ i i', Far i i' → DomZ F ok Z i j → DomZ F ok Z i' j → ∀ a b c d a' b' c' d' : ℝ,
      V i = a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) →
      V i' = a' • U (j - 2) + b' • U (j - 1) + c' • U j + d' • U (j + 1) → d * d' < 0 := by
    intro i i' f D D' a b c d a' b' c' d' q q'
    obtain ⟨f1, f2, _, f4, _⟩ := f
    have o := D.1.2.2.2.2.1
    have o' := D'.1.2.2.2.2.1
    obtain ⟨z1, z2, p1, _⟩ := val hn h j i o
    obtain ⟨z1', z2', p1', _⟩ := val hn h j i' o'
    have e1 := v0 h o (i := i) (.inl rfl)
    have e2 := v0 h o' (i := i') (.inl rfl)
    have g1 := vp h o (i := i') f1 f2
    have g2 := vp h o' (i := i) (fun x => f1 x.symm) f4
    rw [q] at e1 g2
    rw [q'] at e2 g1
    simp only [map_add, map_smul, smul_eq_mul, z1, z2, z1', z2', mul_zero, zero_add] at e1 e2 g1 g2
    exact two p1 p1' e1 e2 g1 g2
  obtain ⟨_, _, _, _, q1⟩ := capV4 hn h z j H i₁ D1
  obtain ⟨_, _, _, _, q2⟩ := capV4 hn h z j H i₂ D2
  obtain ⟨_, _, _, _, q3⟩ := capV4 hn h z j H i₃ D3
  exact three (pair _ _ f12 D1 D2 _ _ _ _ _ _ _ _ q1 q2) (pair _ _ f13 D1 D3 _ _ _ _ _ _ _ _ q1 q3) (pair _ _ f23 D2 D3 _ _ _ _ _ _ _ _ q2 q3)

/-- each vertex is in the span of the three before it -/
theorem next4 [FiniteDimensional ℝ E] (hn : 10 ≤ n) (h : Side V U F ok) (z : Sp4 V U F ok Z) (j : ZMod n) :
    ∃ a b c : ℝ, U (j + 1) = a • U (j - 2) + b • U (j - 1) + c • U j := by
  have H := dep4 hn h z j
  push Not at H
  obtain ⟨a, b, c, d, e, hne⟩ := H
  have hd0 : d ≠ 0 := by
    intro hd0
    have q : a • U (j - 1 - 1) + b • U (j - 1) + c • U (j - 1 + 1) = 0 := by
      rw [show j - 1 - 1 = j - 2 by ring, show j - 1 + 1 = j by ring]
      rw [hd0, zero_smul, add_zero] at e
      exact e
    obtain ⟨ha, hb, hc⟩ := ind3 hn h (j - 1) q
    exact hne ha hb hc hd0
  refine ⟨-(d⁻¹ * a), -(d⁻¹ * b), -(d⁻¹ * c), ?_⟩
  have e' : d • U (j + 1) = -(a • U (j - 2) + b • U (j - 1) + c • U j) := by linear_combination (norm := module) e
  calc U (j + 1) = d⁻¹ • (d • U (j + 1)) := by rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
    _ = _ := by rw [e']; simp only [smul_neg, smul_add, smul_smul, neg_smul, neg_add]

theorem planes4 [NeZero n] [FiniteDimensional ℝ E] (hn : 10 ≤ n) (h : Side V U F ok) (z : Sp4 V U F ok Z) (j k : ZMod n) :
    ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1) := by
  let S := Submodule.span ℝ ({U (j - 1), U j, U (j + 1)} : Set E)
  have key : ∀ m : ℕ, U (j - 1 + m) ∈ S ∧ U (j + m) ∈ S ∧ U (j + 1 + m) ∈ S := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
    | succ m ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have e1 : j - 1 + ((m + 1 : ℕ) : ZMod n) = j + m := by push_cast; ring
      have e2 : j + ((m + 1 : ℕ) : ZMod n) = j + 1 + m := by push_cast; ring
      have e3 : j + 1 + ((m + 1 : ℕ) : ZMod n) = j + 1 + m + 1 := by push_cast; ring
      rw [e1, e2, e3]
      refine ⟨h2, h3, ?_⟩
      obtain ⟨a, b, c, q⟩ := next4 hn h z (j + 1 + m)
      rw [show j + 1 + (m : ZMod n) - 2 = j - 1 + m by ring, show j + 1 + (m : ZMod n) - 1 = j + m by ring] at q
      rw [q]
      exact S.add_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ h2)) (S.smul_mem _ h3)
  have hk : U k ∈ S := by
    have := (key (k - j).val).2.1
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  obtain ⟨a, b, c, q⟩ := Submodule.mem_span_triple.1 hk
  exact ⟨a, b, c, q.symm⟩

/-! ## The two spans meet -/

section
variable [NeZero n] [FiniteDimensional ℝ E]

omit [NeZero n] [FiniteDimensional ℝ E] in
/-- the span of a polygon has dimension 3 -/
theorem dim3 (hn : 10 ≤ n) (h : Side V U F ok) (pU : ∀ j k : ZMod n, ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1)) : finrank ℝ (Submodule.span ℝ (Set.range U)) = 3 := by
  have li : LinearIndependent ℝ ![U (0 - 1), U 0, U (0 + 1)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    obtain ⟨a0, a1, a2⟩ := ind3 hn h 0 hg
    intro k
    fin_cases k
    · exact a0
    · exact a1
    · exact a2
  have e : Submodule.span ℝ (Set.range U) = Submodule.span ℝ (Set.range ![U (0 - 1), U 0, U (0 + 1)]) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      obtain ⟨a, b, c, q⟩ := pU 0 k
      rw [q]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k <;> exact Submodule.subset_span ⟨_, rfl⟩
  rw [e, finrank_span_eq_card li]; rfl

omit [FiniteDimensional ℝ E] in
/-- (2e) no form of a cell is 0 at a common vector of the two spans -/
theorem ne0 (hn : 10 ≤ n) (h : Side V U F ok) (h' : Side U V (fun r t => F t r) (fun r t => ok t r))
    (pU : ∀ j k : ZMod n, ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1)) (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) {y : E}
    (y1 : y ∈ Submodule.span ℝ (Set.range V)) (y2 : y ∈ Submodule.span ℝ (Set.range U)) {t r : ZMod n} (o : ok t r) (e : F t r y = 0) : y = 0 := by
  obtain ⟨s, hs⟩ := Centre.one_sign hn h h' pU pV y1 y2
  have s0 : s = 0 := by rw [← hs t r o, e, sign_zero]
  exact Centre.zero hn h pV y1 fun t' r' o' => by
    have := hs t' r' o'
    rw [s0] at this
    exact sign_eq_zero_iff.1 this

omit [FiniteDimensional ℝ E] in
/-- (2f) the four vertices of the polygons on a cell are independent -/
theorem ind4 (hn : 10 ≤ n) (h : Side V U F ok) (h' : Side U V (fun r t => F t r) (fun r t => ok t r))
    (pU : ∀ j k : ZMod n, ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1)) (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1))
    {t r : ZMod n} (o : ok t r) (a b c d : ℝ) (e : a • V (t - 1) + b • V t + c • U (r - 1) + d • U r = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have y1 : a • V (t - 1) + b • V t ∈ Submodule.span ℝ (Set.range V) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  have q : a • V (t - 1) + b • V t = (-c) • U (r - 1) + (-d) • U r := by linear_combination (norm := module) e
  have y2 : a • V (t - 1) + b • V t ∈ Submodule.span ℝ (Set.range U) := by
    rw [q]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  have y0 := ne0 hn h h' pU pV y1 y2 o (by
    simp only [map_add, map_smul, smul_eq_mul]
    rw [v0 h o (i := t - 1) (.inr (by ring)), v0 h o (i := t) (.inl rfl)]; ring)
  obtain ⟨ha, hb, _⟩ := ind3 hn h' t (a := a) (b := b) (c := 0) (by rw [← y0]; module)
  obtain ⟨hc, hd, _⟩ := ind3 hn h r (a := -c) (b := -d) (c := 0) (by rw [← y0, q]; module)
  exact ⟨ha, hb, neg_eq_zero.1 hc, neg_eq_zero.1 hd⟩

/-- each vector of the space of a cell is in the sum of the two spans -/
theorem in_sup (hn : 10 ≤ n) (h : Side V U F ok) (h' : Side U V (fun r t => F t r) (fun r t => ok t r)) (z : Sp4 V U F ok Z)
    (pU : ∀ j k : ZMod n, ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1)) (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1))
    {t r : ZMod n} (o : ok t r) {W : E} (hW : W ∈ Z t r) : ∃ a b c d : ℝ, W = a • V (t - 1) + b • V t + c • U (r - 1) + d • U r :=
  span4 (z.dim t r o) (z.mv t r o (t - 1) (.inr (by ring))) (z.mv t r o t (.inl rfl)) (z.mu t r o (r - 1) (.inr (by ring))) (z.mu t r o r (.inl rfl))
    (fun a b c d e => ind4 hn h h' pU pV o a b c d e) hW

/-- (2d) the two spans have a common vector that is not 0 -/
theorem meet (hn : 10 ≤ n) (h : Side V U F ok) (h' : Side U V (fun r t => F t r) (fun r t => ok t r)) (z : Sp4 V U F ok Z)
    (pU : ∀ j k : ZMod n, ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1)) (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) :
    Submodule.span ℝ (Set.range V) ⊓ Submodule.span ℝ (Set.range U) ≠ ⊥ := by
  intro hbot
  obtain ⟨j⟩ : Nonempty (ZMod n) := ⟨0⟩
  have n1 := nz1 hn
  have n2 := nz2 hn
  have n3 := nz3 hn
  have mV : ∀ i, V i ∈ Submodule.span ℝ (Set.range V) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have mU : ∀ i, U i ∈ Submodule.span ℝ (Set.range U) := fun i => Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨i, _, _, _, _, _, ⟨⟨o1, _, o3, o4, o5, _⟩, W, hW, hz⟩, _⟩ := z.dom3 j
  obtain ⟨a, b, c, q⟩ := comb4 hn h z i (j + 1) o3 o4 W (hz _ _ o3 ((hW _ _ o3).2.2 (.inr ⟨.inl rfl, .inl rfl⟩))) ((hW _ _ o4).2.2 (.inr ⟨.inl rfl, .inr rfl⟩))
  rw [show j + 1 - 1 = j by ring] at q
  obtain ⟨a', b', c', d', q'⟩ := in_sup hn h h' z pU pV o1 (hz _ _ o1 ((hW _ _ o1).2.2 (.inl ⟨rfl, .inl rfl⟩)))
  have e : a • V i - (a' • V (i - 1 - 1) + b' • V (i - 1)) = c' • U (j - 1) + d' • U j - (b • U j + c • U (j + 1)) := by
    have := q.symm.trans q'
    linear_combination (norm := module) this
  have e0 : a • V i - (a' • V (i - 1 - 1) + b' • V (i - 1)) = 0 := by
    rw [← Submodule.mem_bot ℝ, ← hbot]
    refine ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ (mV _)) (Submodule.add_mem _ (Submodule.smul_mem _ _ (mV _)) (Submodule.smul_mem _ _ (mV _))), ?_⟩
    show a • V i - (a' • V (i - 1 - 1) + b' • V (i - 1)) ∈ Submodule.span ℝ (Set.range U)
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mU _)) (Submodule.smul_mem _ _ (mU _))) (Submodule.add_mem _ (Submodule.smul_mem _ _ (mU _)) (Submodule.smul_mem _ _ (mU _)))
  have ha : a = 0 := by
    have q3 : (-a') • V (i - 1 - 1) + (-b') • V (i - 1) + a • V (i - 1 + 1) = 0 := by
      rw [show i - 1 + 1 = i by ring, ← e0]; module
    exact (ind3 hn h' (i - 1) q3).2.2
  have hc : c = 0 := by
    have q3 : c' • U (j - 1) + (d' - b) • U j + (-c) • U (j + 1) = 0 := by
      rw [← e0, e]; module
    exact neg_eq_zero.1 (ind3 hn h j q3).2.2
  have q2 : W = b • U j := by rw [q, ha, hc]; module
  have e1 := (hW _ _ o5).2.2 (.inr ⟨.inr rfl, .inl rfl⟩)
  rw [q2, map_smul, smul_eq_mul] at e1
  have p1 := up h o5 (j := j) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))
  have hb : b = 0 := (mul_eq_zero.1 e1).resolve_right p1.ne'
  obtain ⟨t, ht⟩ := row h (j + 2)
  have e2 : F t (j + 2) W = 0 := by rw [q2, hb, zero_smul, map_zero]
  rcases (hW _ _ ht).2.1 e2 with ⟨x, _⟩ | ⟨x | x, _⟩
  · exact n2 (by linear_combination x)
  · exact n1 (by linear_combination x)
  · exact n3 (by linear_combination x)

/-- the sum of the two spans has dimension 5 -/
theorem dim5 (hn : 10 ≤ n) (h : Side V U F ok) (h' : Side U V (fun r t => F t r) (fun r t => ok t r)) (z : Sp4 V U F ok Z)
    (pU : ∀ j k : ZMod n, ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1)) (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) :
    finrank ℝ (Submodule.span ℝ (Set.range V) ⊔ Submodule.span ℝ (Set.range U) : Submodule ℝ E) = 5 := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ (Set.range V)) (Submodule.span ℝ (Set.range U))
  rw [dim3 hn h pU, dim3 hn h' pV] at e
  have m1 : 0 < finrank ℝ (Submodule.span ℝ (Set.range V) ⊓ Submodule.span ℝ (Set.range U) : Submodule ℝ E) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact meet hn h h' z pU pV (Submodule.finrank_eq_zero.1 h0)
  obtain ⟨i, _, _, _, _, _, ⟨⟨_, _, o3, o4, _, _⟩, _⟩, _⟩ := z.dom3 0
  have li : LinearIndependent ℝ ![V (i - 1), V i, V (i + 1), U (0 + 1 - 1), U (0 + 1)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_five] at hg
    obtain ⟨a0, a1, a2, a3, a4⟩ := ind5 hn h i (0 + 1) o3 o4 hg
    intro k
    fin_cases k
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
  have le : Submodule.span ℝ (Set.range ![V (i - 1), V i, V (i + 1), U (0 + 1 - 1), U (0 + 1)]) ≤ Submodule.span ℝ (Set.range V) ⊔ Submodule.span ℝ (Set.range U) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨_, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨_, rfl⟩)
  have g5 := Submodule.finrank_mono le
  rw [finrank_span_eq_card li, Fintype.card_fin] at g5
  omega

end

end

/-! ## The forced caps -/

section
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]

/-- the spaces of the cells, for both factors -/
theorem spaces (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (x : V4 n → E) (F : Cl n → Dual ℝ E) (Z : Cl n → Submodule ℝ E)
    (H : ∀ s, FB s → ∀ a, 0 ≤ F s (x a) ∧ (F s (x a) = 0 ↔ I4 s a)) (hZ : ∀ s, FB s → finrank ℝ (Z s) ≤ 4) (hx : ∀ s, FB s → ∀ a, I4 s a → x a ∈ Z s) :
    Sp4 (fun i => x (.inl (.inl i))) (fun j => x (.inl (.inr j))) (fun t r => F (t, r)) (fun t r => FB (t, r)) (fun t r => Z (t, r)) ∧
    Sp4 (fun j => x (.inl (.inr j))) (fun i => x (.inl (.inl i))) (fun r t => F (t, r)) (fun r t => FB (t, r)) (fun r t => Z (t, r)) := by
  have hn' : (55 : ℤ) ≤ n := by exact_mod_cast hn
  have ok : ∀ (a : Fin 8) (j : ZMod n) (s : Cl n), InBd (fam a).1 (3 * j + ((fam a).2 : ZMod n), j) s → FB s := fun a j s h => ⟨(a, j), h⟩
  have pt : ∀ (a : Fin 8) (j t r : ZMod n), FB (t, r) → 0 ≤ F (t, r) (x (.inr (a, j))) ∧
      (F (t, r) (x (.inr (a, j))) = 0 ↔ InBd (fam a).1 (3 * j + ((fam a).2 : ZMod n), j) (t, r)) := fun a j t r h => H (t, r) h (.inr (a, j))
  have mm : ∀ (a : Fin 8) (j t r : ZMod n), FB (t, r) → F (t, r) (x (.inr (a, j))) = 0 → x (.inr (a, j)) ∈ Z (t, r) :=
    fun a j t r h e => hx (t, r) h (.inr (a, j)) ((H (t, r) h (.inr (a, j))).2.1 e)
  have dD : ∀ (a : Fin 8) (b : ℕ), fam a = (.D, b) → ∀ i j : ZMod n, i = 3 * j + (b : ZMod n) →
      DomZ (fun t r => F (t, r)) (fun t r => FB (t, r)) (fun t r => Z (t, r)) i j := by
    intro a b ha i j hi
    have ok := ok a j
    have pt := pt a j
    have mm := mm a j
    simp only [ha, ← hi] at ok pt
    refine ⟨⟨ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_⟩, _, fun t r h => ⟨(pt t r h).1, (pt t r h).2.trans (inBd_D i j t r)⟩, fun t r h e => mm t r h e⟩ <;>
      rw [inBd_D] <;> simp
  have dD' : ∀ (a : Fin 8) (b : ℕ), fam a = (.D', b) → ∀ i j : ZMod n, i = 3 * j + (b : ZMod n) →
      DomZ (fun r t => F (t, r)) (fun r t => FB (t, r)) (fun r t => Z (t, r)) j i := by
    intro a b ha i j hi
    have ok := ok a j
    have pt := pt a j
    have mm := mm a j
    simp only [ha, ← hi] at ok pt
    refine ⟨⟨ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_⟩, _, fun r t h => ⟨(pt t r h).1, (pt t r h).2.trans (inBd_D' i j t r)⟩, fun r t h e => mm t r h e⟩ <;>
      rw [inBd_D'] <;> simp
  have f1 : ∀ (u v : ZMod n) (k : ℤ), k = -5 ∨ k = -10 → u - v = (k : ZMod n) → Far u v := by
    intro u v k hk h
    refine far_of 1 k (by rw [h]; push_cast; ring) ?_ ?_
    · rcases hk with rfl | rfl <;> norm_num <;> linarith
    · rcases hk with rfl | rfl <;> norm_num
  have f3 : ∀ (u v : ZMod n) (k : ℤ), k = 5 ∨ k = 10 → 3 * (u - v) = (k : ZMod n) → Far u v := by
    intro u v k hk h
    refine far_of 3 k (by rw [← h]; push_cast; ring) ?_ ?_
    · rcases hk with rfl | rfl <;> norm_num <;> linarith
    · rcases hk with rfl | rfl <;> norm_num
  refine ⟨⟨fun t r h => hZ _ h, fun t r h i e => hx _ h (.inl (.inl i)) e, fun t r h j e => hx _ h (.inl (.inr j)) e, fun j => ?_⟩,
    ⟨fun r t h => hZ _ h, fun r t h j e => hx _ h (.inl (.inr j)) e, fun r t h i e => hx _ h (.inl (.inl i)) e, fun i => ?_⟩⟩
  · refine ⟨3 * j + ((0 : ℕ) : ZMod n), 3 * j + ((5 : ℕ) : ZMod n), 3 * j + ((10 : ℕ) : ZMod n), f1 _ _ (-5) (.inl rfl) ?_, f1 _ _ (-10) (.inr rfl) ?_,
      f1 _ _ (-5) (.inl rfl) ?_, dD 0 0 rfl _ j rfl, dD 1 5 rfl _ j rfl, dD 2 10 rfl _ j rfl⟩ <;> push_cast <;> ring
  · obtain ⟨r1, h1⟩ := Gen.col' h3 18 i
    obtain ⟨r2, h2⟩ := Gen.col' h3 23 i
    obtain ⟨r4, h4⟩ := Gen.col' h3 28 i
    refine ⟨r1, r2, r4, f3 _ _ 5 (.inl rfl) ?_, f3 _ _ 10 (.inr rfl) ?_, f3 _ _ 5 (.inl rfl) ?_, dD' 3 18 rfl i r1 h1, dD' 4 23 rfl i r2 h2, dD' 5 28 rfl i r4 h4⟩
    · push_cast at h1 h2 ⊢; linear_combination h2 - h1
    · push_cast at h1 h4 ⊢; linear_combination h4 - h1
    · push_cast at h2 h4 ⊢; linear_combination h4 - h2

end

end Flat
open Flat

/-- **The vectors of one pair span a space of dimension 5.** -/
theorem pair_span {n : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (x : V4 n → E) (F : Cl n → Dual ℝ E) (Z : Cl n → Submodule ℝ E)
    (H : ∀ s, FB s → ∀ a, 0 ≤ F s (x a) ∧ (F s (x a) = 0 ↔ I4 s a)) (hZ : ∀ s, FB s → finrank ℝ (Z s) ≤ 4) (hx : ∀ s, FB s → ∀ a, I4 s a → x a ∈ Z s) :
    finrank ℝ (Submodule.span ℝ (Set.range x)) = 5 := by
  have h10 : 10 ≤ n := by omega
  obtain ⟨S1, S2⟩ := Pair.gsides hn h3 x F H
  obtain ⟨z1, z2⟩ := spaces hn h3 x F Z H hZ hx
  have pU := planes4 h10 S1 z1
  have pV := planes4 h10 S2 z2
  have e : Submodule.span ℝ (Set.range x) = Submodule.span ℝ (Set.range fun i => x (.inl (.inl i))) ⊔ Submodule.span ℝ (Set.range fun j => x (.inl (.inr j))) := by
    refine le_antisymm ?_ (sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_))
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      rcases a with (i | j) | c
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
      · obtain ⟨s, hs⟩ : ∃ s, InBd (fam c.1).1 (fce c) s := by
          obtain ⟨e, he⟩ : ∃ e, e ∈ (fam c.1).1.bd := List.exists_mem_of_ne_nil _ (by cases (fam c.1).1 <;> simp [Kind.bd])
          exact ⟨_, e, he, rfl⟩
        have hb : FB s := ⟨c, hs⟩
        obtain ⟨a, b, d, g, q⟩ := in_sup h10 S1 S2 z1 pU pV (t := s.1) (r := s.2) hb (hx s hb (.inr c) hs)
        rw [q]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨_, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨_, rfl⟩)))) (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨_, rfl⟩))))
          (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨_, rfl⟩)))
    · rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
  rw [e]
  exact dim5 h10 S1 S2 z1 pU pV

end PT4.Dim

#print axioms PT4.Dim.pair_span
