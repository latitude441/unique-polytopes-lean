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

Objects. The notation is that of dimension 4 (space R^5). A cell is a pair s = (t, r) of residues modulo n with the form T_s. VE_i, UE_j are the vertices of the two polygons. The forced caps are the caps of the eight families (D,0), (D,5), (D,10), (D',18), (D',23), (D',28), (X,35), (X',45); the cap of a family with the number b in row j has the centre (3j + b, j). FB(s): s is in the rim of a forced cap. FV(s): s is in no hole of a forced cap. V4 is the set of the labels of the VE_i, UE_j and the forced caps, g4 the list of these vectors, and I4(s, a) the incidence table (t = i or i + 1; r = j or j + 1; s in the rim of a). A realization of the table at the rim cells (BRz) is a family x of vectors of E and of forms F_s on E, with F_s(x_a) >= 0, and F_s(x_a) = 0 if and only if I4(s, a), for all s with FB(s) and all a in V4.
Three residues are far (Far) if they differ by none of 0, 1, -1, 2, -2. A structure Side for (V, U, F, ok) collects what the general theorems need for one factor: the sign tables of the V_i and U_j at the cells with ok, for each row three domino caps with pairwise far columns, for each column a domino cap, and for each column a plus cap. Here a domino cap at (i, j) is a vector with the sign table of D(i, j) whose rim cells satisfy ok, and a plus cap is the same for X(i, j).

gsides. Let n >= 55, 3 invertible, x and F a realization. The polygon tables are part of the hypothesis. All rim cells of forced caps satisfy FB. The caps of the families (D, b) are domino caps for the first factor, and (X, 35) gives plus caps; with the coordinates exchanged, the families (D', b) and (X', 45) do this for the second factor (the rims are inBd_D, inBd_D', inBd_X, inBd_X'). In the row j the caps D have the columns 3j, 3j + 5, 3j + 10. The differences are -5, -10, -5, so the columns are far for n >= 55. For a given column i there is a row j with i = 3j + b, since 3 is invertible (col'). In the column i the caps D' have the rows r1, r2, r4 with i = 3 r1 + 18 = 3 r2 + 23 = 3 r4 + 28. So 3 (r1 - r2) = 5, 3 (r1 - r4) = 10, 3 (r2 - r4) = 5, and the rows are far by far_of. The other conditions of the second factor are direct: row j has the cap D' with the number 18 and the cap X'.

gcol3, grow3. Each column has three different rows with rim cells: below the caps D' with the numbers 18, 23, 28 in this column. The rows are different, because 18, 23, 28 are different modulo n. Each row r has three rim cells: left of the caps D with the numbers 0, 5, 10 in this row.

gve_kernel. Let T_s(x) = 0 for all rim cells s in the columns i and i + 1. In the column i there are three rim cells (i, r). So cos(ang r) x2 + sin(ang r) x3 has the same value for three different r. Three points of a circle are not on a line (circle3), so x2 = x3 = 0. Then x4 = cos(ang t) x0 + sin(ang t) x1 for t = i and t = i + 1. These two equations have the solutions c VE_i (two_eq). gue_kernel is the same for UE_j.
bkernel. If T_s(x) = 0 for all rim cells s with I4(s, a), then x is a multiple of g4(a). For the polygon vertices this is gve_kernel and gue_kernel, for a forced cap it is cap_kernel, applied to the rim of the cap.

g4_height. The last coordinate of a polygon vertex is cos(th/2). That of a forced cap is p cos(th/2) + Q cos th for the kinds D and D', and (p + q) cos th for the kinds X and X', with p = 1 - cos th, q = cos th - cos(2 th), Q = cos(th/2) - cos(3 th/2). For n >= 7 the numbers p, q, Q, cos th and cos(th/2) are positive (level_pos), so all these coordinates are positive (lemma height).
gforms_sep. If T_s(y) = 0 for all rim cells, then by bkernel y is a multiple of VE_0 and a multiple of UE_0. The first has the coordinates 2, 3 equal to 0 and the second has the coordinates 0, 1 equal to 0. As (cos, sin) of an angle is not (0, 0), the factor is 0 and y = 0.

gglue. Let dim E = 5, x and F a realization, and o in E with F_s(o) > 0 at all rim cells, and suppose that F_(t,r)(x(VE_i)) = F_(t,r)(o) c_i A(t - i) with c_i > 0, and the same for the second factor with A(r - j). Here A(u) = cos(th/2) - cos(ang u - th/2). By the lemma two_vec there are Y1, Y2, Z1, Z2 in E with F_(t,r)(Y1) = -F_(t,r)(o) cos(ang t), F_(t,r)(Y2) = -F_(t,r)(o) sin(ang t), and in the same way for Z1, Z2 with r. Let g(y) = y0 Y1 + y1 Y2 + y2 Z1 + y3 Z2 + y4 o. Then F_s(g(y)) = F_s(o) T_s(y) for all rim cells s. If g(y) = 0, then T_s(y) = 0 for all rim cells and y = 0 by gforms_sep. So g is injective, and it is bijective because both dimensions are 5. For a label a let x_a = g(y). For each rim cell s with I4(s, a), 0 = F_s(x_a) = F_s(o) T_s(y), so T_s(y) = 0. By bkernel y = c g4(a), and x_a = c g(g4(a)). There is a rim cell s with not I4(s, a): otherwise T_s(g4(a)) = 0 for all rim cells and g4(a) = 0, which contradicts the positive height. At this s both F_s(x_a) and T_s(g4(a)) are positive (g4_sign; a rim cell is in no hole by fb_fv), and F_s(x_a) = F_s(o) c T_s(g4(a)). So c > 0.

gunique, pair_unique. gsides gives the two Sides. The general theorems for Sides give: the vectors of each polygon span a space of dimension 3 (planes); there is a common centre o in both spaces with F_s(o) > 0 at all rim cells, and the two spaces span E (centre); the levels are as required in gglue (levels). gglue gives the claim.

=== STATEMENTS
* gsides : Let n >= 55 and let 3 be invertible modulo n. Let E be a real vector space, x : V4 -> E and F a family of linear forms on E, one for each cell, such that for all cells s in a rim of a forced cap and all a in V4: F_s(x_a) >= 0, and F_s(x_a) = 0 if and only if I4(s, a). Then the structure Side holds for both factors, with the set of the cells FB: for (V, U, F) = (x at the first polygon, x at the second polygon, (t, r) -> F_(t,r)), and for (x at the second polygon, x at the first polygon, (r, t) -> F_(t,r)). Side means: at each rim cell the forms are >= 0 at the V_i with zeros exactly for t = i or t = i + 1, and >= 0 at the U_j with zeros exactly for r = j or r = j + 1; for each j there are domino caps (Dom) at (i1, j), (i2, j), (i3, j) where i1, i2, i3 differ pairwise by none of 0, 1, -1, 2, -2; for each i there is a j with a domino cap at (i, j); for each i there is a j with a plus cap (Plus) at (i, j).
  Reader verdict: FAITHFUL
* gcol3 : Let n >= 55 and let 3 be invertible modulo n. For every residue t there are three pairwise different residues r1, r2, r3 such that (t, r1), (t, r2), (t, r3) are in rims of forced caps.
  Reader verdict: FAITHFUL
* grow3 : Let n >= 55. For every residue r there are three pairwise different residues t1, t2, t3 such that (t1, r), (t2, r), (t3, r) are in rims of forced caps.
  Reader verdict: FAITHFUL
* bkernel : Let n >= 55 and let 3 be invertible modulo n. Let a be in V4 and x in R^5 with T_s(x) = 0 for all cells s that are in the rim of a forced cap and have I4(s, a). Then x = c g4(a) for some real c.
  Reader verdict: FAITHFUL
* g4_height : For n >= 7 and every a in V4, the last coordinate (number 4, counted from 0) of g4(a) is positive.
  Reader verdict: FAITHFUL
* gforms_sep : Let n >= 55 and let 3 be invertible modulo n. If y in R^5 has T_s(y) = 0 for all cells s in rims of forced caps, then y = 0.
  Reader verdict: FAITHFUL
* pair_unique : Let n >= 55 and let 3 be invertible modulo n. Let E be a real vector space of dimension 5, x : V4 -> E and F a family of linear forms on E, one for each cell, such that for all cells s in a rim of a forced cap and all a in V4: F_s(x_a) >= 0, and F_s(x_a) = 0 if and only if I4(s, a). Then there are a linear isomorphism g from R^5 onto E and real numbers c_a with c_a > 0 and x_a = c_a g(g4(a)) for all a in V4.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap PT4.Cap.Comb PT4.Cap.Ker PT4.Cap.Gen

namespace Pair

section
variable {n : ℕ}

theorem bfb (a : Fin 8 × ZMod n) (s : Cl n) (h : InBd (fam a.1).1 (fce a) s) : FB s := ⟨a, h⟩

/-- a realization of the table of one pair at the boundary cells -/
def BRz {E : Type} [AddCommGroup E] [Module ℝ E] (x : V4 n → E) (F : Cl n → Dual ℝ E) : Prop :=
  ∀ s, FB s → ∀ a, 0 ≤ F s (x a) ∧ (F s (x a) = 0 ↔ I4 s a)

/-- the two factors of a realization -/
theorem gsides (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) {E : Type} [AddCommGroup E] [Module ℝ E] (x : V4 n → E) (F : Cl n → Dual ℝ E)
    (H : BRz x F) :
    Side (fun i => x (.inl (.inl i))) (fun j => x (.inl (.inr j))) (fun t r => F (t, r)) (fun t r => FB (t, r)) ∧
    Side (fun j => x (.inl (.inr j))) (fun i => x (.inl (.inl i))) (fun r t => F (t, r)) (fun r t => FB (t, r)) := by
  have hn' : (55 : ℤ) ≤ n := by exact_mod_cast hn
  have ok : ∀ (a : Fin 8) (j : ZMod n) (s : Cl n), InBd (fam a).1 (3 * j + ((fam a).2 : ZMod n), j) s → FB s :=
    fun a j s h => ⟨(a, j), h⟩
  have pt : ∀ (a : Fin 8) (j t r : ZMod n), FB (t, r) → 0 ≤ F (t, r) (x (.inr (a, j))) ∧
      (F (t, r) (x (.inr (a, j))) = 0 ↔ InBd (fam a).1 (3 * j + ((fam a).2 : ZMod n), j) (t, r)) :=
    fun a j t r h => H (t, r) h (.inr (a, j))
  have dD : ∀ (a : Fin 8) (b : ℕ), fam a = (.D, b) → ∀ i j : ZMod n, i = 3 * j + (b : ZMod n) →
      Dom (fun t r => F (t, r)) (fun t r => FB (t, r)) i j := by
    intro a b ha i j hi
    have ok := ok a j
    have pt := pt a j
    simp only [ha, ← hi] at ok pt
    refine ⟨⟨ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_⟩, _, fun t r h => ⟨(pt t r h).1, (pt t r h).2.trans (inBd_D i j t r)⟩⟩ <;>
      rw [inBd_D] <;> simp
  have dD' : ∀ (a : Fin 8) (b : ℕ), fam a = (.D', b) → ∀ i j : ZMod n, i = 3 * j + (b : ZMod n) →
      Dom (fun r t => F (t, r)) (fun r t => FB (t, r)) j i := by
    intro a b ha i j hi
    have ok := ok a j
    have pt := pt a j
    simp only [ha, ← hi] at ok pt
    refine ⟨⟨ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_⟩, _, fun r t h => ⟨(pt t r h).1, (pt t r h).2.trans (inBd_D' i j t r)⟩⟩ <;>
      rw [inBd_D'] <;> simp
  have dX : ∀ i j : ZMod n, i = 3 * j + ((35 : ℕ) : ZMod n) → Plus (fun t r => F (t, r)) (fun t r => FB (t, r)) i j := by
    intro i j hi
    have ok := ok 6 j
    have pt := pt 6 j
    simp only [show fam 6 = (.X, 35) from rfl, ← hi] at ok pt
    refine ⟨⟨ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_⟩, _, fun t r h => ⟨(pt t r h).1, (pt t r h).2.trans (inBd_X i j t r)⟩⟩ <;>
      rw [inBd_X] <;> simp
  have dX' : ∀ i j : ZMod n, i = 3 * j + ((45 : ℕ) : ZMod n) → Plus (fun r t => F (t, r)) (fun r t => FB (t, r)) j i := by
    intro i j hi
    have ok := ok 7 j
    have pt := pt 7 j
    simp only [show fam 7 = (.X', 45) from rfl, ← hi] at ok pt
    refine ⟨⟨ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_, ok _ ?_⟩, _, fun r t h => ⟨(pt t r h).1, (pt t r h).2.trans (inBd_X' i j t r)⟩⟩ <;>
      rw [inBd_X'] <;> simp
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
  refine ⟨⟨fun t r h i => H (t, r) h (.inl (.inl i)), fun t r h j => H (t, r) h (.inl (.inr j)), fun j => ?_, fun i => ?_, fun i => ?_⟩,
    ⟨fun r t h j => H (t, r) h (.inl (.inr j)), fun r t h i => H (t, r) h (.inl (.inl i)), fun i => ?_, fun j => ?_, fun j => ?_⟩⟩
  · refine ⟨3 * j + ((0 : ℕ) : ZMod n), 3 * j + ((5 : ℕ) : ZMod n), 3 * j + ((10 : ℕ) : ZMod n), f1 _ _ (-5) (.inl rfl) ?_, f1 _ _ (-10) (.inr rfl) ?_,
      f1 _ _ (-5) (.inl rfl) ?_, dD 0 0 rfl _ j rfl, dD 1 5 rfl _ j rfl, dD 2 10 rfl _ j rfl⟩ <;> push_cast <;> ring
  · obtain ⟨j, hj⟩ := col' h3 0 i
    exact ⟨j, dD 0 0 rfl i j hj⟩
  · obtain ⟨j, hj⟩ := col' h3 35 i
    exact ⟨j, dX i j hj⟩
  · obtain ⟨r1, h1⟩ := col' h3 18 i
    obtain ⟨r2, h2⟩ := col' h3 23 i
    obtain ⟨r4, h4⟩ := col' h3 28 i
    refine ⟨r1, r2, r4, f3 _ _ 5 (.inl rfl) ?_, f3 _ _ 10 (.inr rfl) ?_, f3 _ _ 5 (.inl rfl) ?_, dD' 3 18 rfl i r1 h1, dD' 4 23 rfl i r2 h2, dD' 5 28 rfl i r4 h4⟩
    · push_cast at h1 h2 ⊢; linear_combination h2 - h1
    · push_cast at h1 h4 ⊢; linear_combination h4 - h1
    · push_cast at h2 h4 ⊢; linear_combination h4 - h2
  · exact ⟨_, dD' 3 18 rfl _ j rfl⟩
  · exact ⟨_, dX' _ j rfl⟩

end

section
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem gcol3 (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (t : ZMod n) :
    ∃ r₁ r₂ r₃ : ZMod n, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ FB (t, r₁) ∧ FB (t, r₂) ∧ FB (t, r₃) := by
  obtain ⟨j₁, h1⟩ := col' h3 18 t
  obtain ⟨j₂, h2⟩ := col' h3 23 t
  obtain ⟨j₃, h4⟩ := col' h3 28 t
  have ne : ∀ (a b : ℕ) (j j' : ZMod n), a < b → b < 55 → t = 3 * j + (a : ZMod n) → t = 3 * j' + (b : ZMod n) → j + ((-1 : ℤ) : ZMod n) ≠ j' + ((-1 : ℤ) : ZMod n) := by
    intro a b j j' hab hb e e' h
    have h5 : j = j' := add_right_cancel h
    subst h5
    exact small_ne hn a b hab hb (add_left_cancel (e.symm.trans e'))
  have v1 := bfb (3, j₁) (t, j₁ + ((-1 : ℤ) : ZMod n)) ⟨(0, -1), by simp [fam, Kind.bd], by simp [shift, fce, fam]; simpa using h1⟩
  have v2 := bfb (4, j₂) (t, j₂ + ((-1 : ℤ) : ZMod n)) ⟨(0, -1), by simp [fam, Kind.bd], by simp [shift, fce, fam]; simpa using h2⟩
  have v3 := bfb (5, j₃) (t, j₃ + ((-1 : ℤ) : ZMod n)) ⟨(0, -1), by simp [fam, Kind.bd], by simp [shift, fce, fam]; simpa using h4⟩
  exact ⟨_, _, _, ne 18 23 _ _ (by norm_num) (by norm_num) h1 h2, ne 18 28 _ _ (by norm_num) (by norm_num) h1 h4, ne 23 28 _ _ (by norm_num) (by norm_num) h2 h4, v1, v2, v3⟩

omit [NeZero n] in
theorem grow3 (hn : 55 ≤ n) (r : ZMod n) :
    ∃ t₁ t₂ t₃ : ZMod n, t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧ FB (t₁, r) ∧ FB (t₂, r) ∧ FB (t₃, r) := by
  have ne : ∀ (a b : ℕ), a < b → b < 55 → 3 * r + (a : ZMod n) + ((-1 : ℤ) : ZMod n) ≠ 3 * r + (b : ZMod n) + ((-1 : ℤ) : ZMod n) := by
    intro a b hab hb h
    exact small_ne hn a b hab hb (add_left_cancel (add_right_cancel h))
  have v1 := bfb (0, r) (3 * r + ((0 : ℕ) : ZMod n) + ((-1 : ℤ) : ZMod n), r) ⟨(-1, 0), by simp [fam, Kind.bd], by simp [shift, fce, fam]⟩
  have v2 := bfb (1, r) (3 * r + ((5 : ℕ) : ZMod n) + ((-1 : ℤ) : ZMod n), r) ⟨(-1, 0), by simp [fam, Kind.bd], by simp [shift, fce, fam]⟩
  have v3 := bfb (2, r) (3 * r + ((10 : ℕ) : ZMod n) + ((-1 : ℤ) : ZMod n), r) ⟨(-1, 0), by simp [fam, Kind.bd], by simp [shift, fce, fam]⟩
  exact ⟨_, _, _, ne 0 5 (by norm_num) (by norm_num), ne 0 10 (by norm_num) (by norm_num), ne 5 10 (by norm_num) (by norm_num), v1, v2, v3⟩

theorem gve_kernel (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (i : ZMod n) (x : E5)
    (h : ∀ s : Cl n, FB s → (s.1 = i ∨ s.1 = i + 1) → T s x = 0) : ∃ c : ℝ, x = c • VE i := by
  have key : ∀ t : ZMod n, (t = i ∨ t = i + 1) → x 2 = 0 ∧ x 3 = 0 := by
    intro t ht
    obtain ⟨r₁, r₂, r₃, h12, h13, h23, v1, v2, v3⟩ := gcol3 hn h3 t
    have f := fun r (hv : FB (t, r)) => h (t, r) hv ht
    simp only [T_apply] at f
    refine circle3 r₁ r₂ r₃ h12 h13 h23 0 (x 2) (x 3) (x 4 - Real.cos (ang t) * x 0 - Real.sin (ang t) * x 1) ?_ ?_ ?_
    · rw [add_zero]; linear_combination -(f r₁ v1)
    · rw [add_zero]; linear_combination -(f r₂ v2)
    · rw [add_zero]; linear_combination -(f r₃ v3)
  obtain ⟨z2, z3⟩ := key i (.inl rfl)
  have eq : ∀ t : ZMod n, (t = i ∨ t = i + 1) → x 4 = Real.cos (ang t) * x 0 + Real.sin (ang t) * x 1 := by
    intro t ht
    obtain ⟨r₁, _, _, _, _, _, v1, _, _⟩ := gcol3 hn h3 t
    have f := h (t, r₁) v1 ht
    rw [T_apply, z2, z3] at f
    linear_combination f
  obtain ⟨c, c0, c1, c4⟩ := two_eq (by omega) i (x 0) (x 1) (x 4) (eq i (.inl rfl)) (eq (i + 1) (.inr rfl))
  refine ⟨c, ?_⟩
  funext k
  fin_cases k
  · simpa [VE] using c0
  · simpa [VE] using c1
  · simpa [VE] using z2
  · simpa [VE] using z3
  · simpa [VE] using c4

theorem gue_kernel (hn : 55 ≤ n) (j : ZMod n) (x : E5)
    (h : ∀ s : Cl n, FB s → (s.2 = j ∨ s.2 = j + 1) → T s x = 0) : ∃ c : ℝ, x = c • UE j := by
  have key : ∀ r : ZMod n, (r = j ∨ r = j + 1) → x 0 = 0 ∧ x 1 = 0 := by
    intro r hr
    obtain ⟨t₁, t₂, t₃, h12, h13, h23, v1, v2, v3⟩ := grow3 hn r
    have f := fun t (hv : FB (t, r)) => h (t, r) hv hr
    simp only [T_apply] at f
    refine circle3 t₁ t₂ t₃ h12 h13 h23 0 (x 0) (x 1) (x 4 - Real.cos (ang r) * x 2 - Real.sin (ang r) * x 3) ?_ ?_ ?_
    · rw [add_zero]; linear_combination -(f t₁ v1)
    · rw [add_zero]; linear_combination -(f t₂ v2)
    · rw [add_zero]; linear_combination -(f t₃ v3)
  obtain ⟨z0, z1⟩ := key j (.inl rfl)
  have eq : ∀ r : ZMod n, (r = j ∨ r = j + 1) → x 4 = Real.cos (ang r) * x 2 + Real.sin (ang r) * x 3 := by
    intro r hr
    obtain ⟨t₁, _, _, _, _, _, v1, _, _⟩ := grow3 hn r
    have f := h (t₁, r) v1 hr
    rw [T_apply, z0, z1] at f
    linear_combination f
  obtain ⟨c, c0, c1, c4⟩ := two_eq (by omega) j (x 2) (x 3) (x 4) (eq j (.inl rfl)) (eq (j + 1) (.inr rfl))
  refine ⟨c, ?_⟩
  funext k
  fin_cases k
  · simpa [UE] using z0
  · simpa [UE] using z1
  · simpa [UE] using c0
  · simpa [UE] using c1
  · simpa [UE] using c4

theorem bkernel (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (a : V4 n) (x : E5)
    (h : ∀ s : Cl n, FB s → I4 s a → T s x = 0) : ∃ c : ℝ, x = c • g4 n a := by
  rcases a with (i | j) | a
  · exact gve_kernel hn h3 i x h
  · exact gue_kernel hn j x h
  · exact cap_kernel (by omega) (fam a.1).1 (fce a) x fun e he => h _ ⟨a, e, he, rfl⟩ ⟨e, he, rfl⟩

theorem g4_height (hn : 7 ≤ n) (a : V4 n) : 0 < g4 n a 4 := by
  rcases a with (i | j) | a
  · exact height hn (z0 n) (.inl (.inl i))
  · exact height hn (z0 n) (.inl (.inr j))
  · exact height hn (z0 n) (.inr (.inl a))

theorem gforms_sep (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (y : E5) (h0 : ∀ s : Cl n, FB s → T s y = 0) : y = 0 := by
  obtain ⟨c0, e0⟩ := bkernel hn h3 (.inl (.inl 0)) y (fun s hs _ => h0 s hs)
  obtain ⟨c1, e1⟩ := bkernel hn h3 (.inl (.inr 0)) y (fun s hs _ => h0 s hs)
  have b0 : ∀ k, y k = c0 * (VE (0 : ZMod n)) k := fun k => by rw [e0]; rfl
  have b1 : ∀ k, y k = c1 * (UE (0 : ZMod n)) k := fun k => by rw [e1]; rfl
  have c00 : c0 = 0 := by
    have a0 := (b0 0).symm.trans (b1 0)
    have a1 := (b0 1).symm.trans (b1 1)
    simp only [VE, UE, Matrix.cons_val, mul_zero] at a0 a1
    by_contra hne
    have q0 := (mul_eq_zero.1 a0).resolve_left hne
    have q1 := (mul_eq_zero.1 a1).resolve_left hne
    have := Real.sin_sq_add_cos_sq (ang (0 : ZMod n) + th n / 2)
    rw [q0, q1] at this; norm_num at this
  rw [e0, c00, zero_smul]

theorem gglue (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hd : finrank ℝ E = 5) (x : V4 n → E) (F : Cl n → Dual ℝ E) (H : BRz x F) (o : E) (o3 : ∀ s, FB s → 0 < F s o)
    (hV : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ t r, FB (t, r) → F (t, r) (x (.inl (.inl i))) = F (t, r) o * (c * A (t - i)))
    (hU : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ r t, FB (t, r) → F (t, r) (x (.inl (.inr j))) = F (t, r) o * (c * A (r - j))) :
    ∃ (g : E5 ≃ₗ[ℝ] E) (c : V4 n → ℝ), ∀ a, 0 < c a ∧ x a = c a • g (g4 n a) := by
  have h7 : 7 ≤ n := by omega
  obtain ⟨Y1, Y2, hY⟩ := two_vec h7 (G := fun t r => F (t, r)) (ok := fun t r => FB (t, r)) (fun i => x (.inl (.inl i))) o hV
  obtain ⟨Z1, Z2, hZ⟩ := two_vec h7 (G := fun r t => F (t, r)) (ok := fun r t => FB (t, r)) (fun j => x (.inl (.inr j))) o hU
  obtain ⟨g, hg⟩ : ∃ g : E5 →ₗ[ℝ] E, ∀ y, g y = y 0 • Y1 + y 1 • Y2 + y 2 • Z1 + y 3 • Z2 + y 4 • o :=
    ⟨(LinearMap.proj 0 : E5 →ₗ[ℝ] ℝ).smulRight Y1 + (LinearMap.proj 1 : E5 →ₗ[ℝ] ℝ).smulRight Y2 + (LinearMap.proj 2 : E5 →ₗ[ℝ] ℝ).smulRight Z1 +
      (LinearMap.proj 3 : E5 →ₗ[ℝ] ℝ).smulRight Z2 + (LinearMap.proj 4 : E5 →ₗ[ℝ] ℝ).smulRight o, fun y => by simp⟩
  have key : ∀ s, FB s → ∀ y, F s (g y) = F s o * T s y := by
    rintro ⟨t, r⟩ hs y
    have a1 := hY t r hs
    have a2 := hZ r t hs
    rw [hg, T_apply]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [a1.1, a1.2, a2.1, a2.2]; ring
  have inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    refine gforms_sep hn h3 y (fun s hs => ?_)
    have := key s hs y
    rw [hy, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (o3 s hs).ne'
  let g' : E5 ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveOfFinrankEq g inj (by rw [hd]; simp)
  have hg' : ∀ y, g' y = g y := fun y => rfl
  have main : ∀ a, ∃ c : ℝ, 0 < c ∧ x a = c • g' (g4 n a) := by
    intro a
    obtain ⟨y, hy⟩ : ∃ y, g' y = x a := g'.surjective _
    have h1 : ∀ s, FB s → F s (x a) = F s o * T s y := fun s hs => by rw [← hy, hg', key s hs]
    obtain ⟨c, hc⟩ := bkernel hn h3 a y (fun s hs hi => by
      have a1 := (H s hs a).2.2 hi
      rw [h1 s hs] at a1
      exact (mul_eq_zero.1 a1).resolve_left (o3 s hs).ne')
    refine ⟨c, ?_, by rw [← hy, hc, map_smul]⟩
    obtain ⟨s, hs, hi⟩ : ∃ s, FB s ∧ ¬ I4 s a := by
      by_contra hcon
      push Not at hcon
      have := g4_height h7 a
      rw [gforms_sep hn h3 (g4 n a) (fun s hs => (g4_sign h7 s (Gen.fb_fv hn s hs) a).2.2 (hcon s hs))] at this
      exact lt_irrefl _ this
    have p1 := lt_of_le_of_ne (H s hs a).1 (fun e => hi ((H s hs a).2.1 e.symm))
    have p2 := lt_of_le_of_ne (g4_sign h7 s (Gen.fb_fv hn s hs) a).1 (fun e => hi ((g4_sign h7 s (Gen.fb_fv hn s hs) a).2.1 e.symm))
    rw [h1 s hs, hc, map_smul, smul_eq_mul] at p1
    have p3 : 0 < c * T s (g4 n a) := (mul_pos_iff_of_pos_left (o3 s hs)).1 p1
    exact (mul_pos_iff_of_pos_right p2).1 p3
  choose c hc using main
  exact ⟨g', c, hc⟩

theorem gunique (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hd : finrank ℝ E = 5) (x : V4 n → E) (F : Cl n → Dual ℝ E) (H : BRz x F) :
    ∃ (g : E5 ≃ₗ[ℝ] E) (c : V4 n → ℝ), ∀ a, 0 < c a ∧ x a = c a • g (g4 n a) := by
  have h10 : 10 ≤ n := by omega
  obtain ⟨S1, S2⟩ := gsides hn h3 x F H
  have pU := planes h10 hd S1
  have pV := planes h10 hd S2
  obtain ⟨o, o1, o2, o3, o4⟩ := centre h10 hd S1 S2 pU pV
  have l1 := levels h10 hd S1 S2 pU pV o o1 o2 o3 o4
  have l2 := levels h10 hd S2 S1 pV pU o o2 o1 (fun r t h => o3 t r h) (fun y => by
    obtain ⟨a, ha, b, hb, e⟩ := o4 y
    exact ⟨b, hb, a, ha, by rw [e, add_comm]⟩)
  exact gglue hn h3 hd x F H o (fun s hs => o3 s.1 s.2 hs) l1 l2

end

end Pair

/-- **One pair is standard.** -/
theorem pair_unique {n : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hd : finrank ℝ E = 5) (x : V4 n → E) (F : Cl n → Dual ℝ E)
    (H : ∀ s, FB s → ∀ a, 0 ≤ F s (x a) ∧ (F s (x a) = 0 ↔ I4 s a)) :
    ∃ (g : E5 ≃ₗ[ℝ] E) (c : V4 n → ℝ), ∀ a, 0 < c a ∧ x a = c a • g (g4 n a) := Pair.gunique hn h3 hd x F H

end PT4.Dim

#print axioms PT4.Dim.Pair.gsides
#print axioms PT4.Dim.pair_unique
