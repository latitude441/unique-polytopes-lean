/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DimSix.Main
public import Library.LinkedCaps.Combinatorics
public import Library.Caps.Kernel
public import Library.Caps.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 3.5 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" (the theorem kernel) and part of Lemma 3.6 (the theorems model and hpoly).

Objects. n is a natural number, theta = 2 pi/n, and the indices are residues modulo n. A cell is a pair s = (t, r). Its form is T_s(y) = y_4 - cos(ang t) y_0 - sin(ang t) y_1 - cos(ang r) y_2 - sin(ang r) y_3 on R^5. The vertices are the vectors VE_i and UE_j of the two polygons and the caps. The forced caps have the residue t - 5r of their place in the list: D with 19 and 22, D' with 16 and 31, X with 0, X' with 8. The optional caps O are at the places z(k). Good z means that the places z(k) are pairwise different and that each residue is an odd number 2e + 1 with 18 <= e and 2e + 12 <= n (from 37 to n - 11). A cell is valid (open) if it is in the hole of no cap. Inc z s a means that the vertex a is on the facet of the cell s: s.1 is i or i+1 for VE_i, s.2 is j or j+1 for UE_j, and s is in the rim of the cap for a cap. Rz z x F means that vectors x_a and linear forms F_s have the signs of the table at all valid cells: F_s(x_a) >= 0, and = 0 if and only if Inc z s a.
In Lean the polygon vertices are numbered so that VE_i is between the directions i and i + 1.

small_ne. Two different numbers below 42 <= n are different modulo n.

kernel. The case of a cap: all rim cells are valid (bd_valid), and the forms of the rim cells have a common kernel of dimension 1 (cap_kernel, a computation for each of the five kinds). The case VE_i: each column has three valid cells, in the rows j-1, j+2, j+5 of two linked caps D' (col3; here 5 must be a unit modulo n). For t = i the three equations say that a trigonometric function p cos(ang r) + q sin(ang r) with p = y_2, q = y_3 has the same value at three different r. Three points of a circle are not on a line, so y_2 = y_3 = 0 (circle3). Then y_4 = cos(ang t) y_0 + sin(ang t) y_1 for t = i and t = i + 1. These two equations have the multiples of VE_i as solutions (two_eq). The case UE_j is the same with rows (row3).

VE_sign, UE_sign. T_s(VE_i) = cos(theta/2) - cos(ang(s.1 - i) - theta/2). This is 0 if s.1 - i is 0 or 1, and positive for all other residues, because the angle is then between 3 theta/2 and 2 pi - 3 theta/2. The proofs are those of the same names in the library of caps.

model. For the polygon vertices use the two sign statements. A cap is negative in its hole, 0 on its rim and positive at all other cells (cap_sign). A valid cell is in no hole.

span_top. If the vectors do not span R^5, then a nonzero linear form f vanishes at all of them. Its values at VE_0, VE_1, VE_2 give three equations of the type of circle3, so the coefficients f_0, f_1 are 0. In the same way f_2 = f_3 = 0 with the UE_j, and then f_4 cos(theta/2) = 0. So f = 0, a contradiction.

height. The last coordinate is cos(theta/2) for the polygon vertices, and a sum of positive terms for the caps, for example (1 - cos theta) cos(theta/2) + Q cos theta for D.

centre_hole. The offset (0, 0) is in the hole list of each kind.

hpoly. Span and height are done. For each vertex a we need a form that is 0 at x_a and positive at all other x_b. Take the sum of T_s over all valid cells s with Inc z s a. It is 0 at a and >= 0 at each b. If it is 0 at b, then all these T_s are 0 at x_b, so by the theorem kernel x_b = c x_a. The heights give c > 0. Two listed vectors on one ray have the same name (label): a cap is negative at its centre cell and no polygon vertex is negative at a cell; two caps with a common hole cell are equal (hole_inj); two polygon vertices of one kind with the same zero columns are equal; and VE_i, UE_j are not parallel. So a = b.

glue. By the hypothesis hV, each vertex VE_i has at (t, r) the value F(o) c A(t - i), with A(k) = cos(theta/2) - cos(ang k - theta/2). From i = 0 and i = 1 one gets two vectors Y_1, Y_2 of E with F_{t,r}(Y_1) = -F(o) cos(ang t) and F_{t,r}(Y_2) = -F(o) sin(ang t) for all valid cells (two_vec). In the same way there are Z_1, Z_2 for the rows. Let g(y) = y_0 Y_1 + y_1 Y_2 + y_2 Z_1 + y_3 Z_2 + y_4 o. Then F_s(g(y)) = F_s(o) T_s(y) for each valid cell s. If g(y) = 0, then all T_s(y) are 0, so y is a multiple of VE_0 and of UE_0, and y = 0 (forms_sep). So g is a bijection, because both spaces have dimension 5. Let a be a vertex and x_a = g(y). For each valid s with Inc z s a, T_s(y) = 0. So y = c x_a(model) by the theorem kernel. There is a valid cell that is not in Inc for a; there both values are positive, so c > 0.

=== STATEMENTS
* small_ne : Let n >= 42 and let a < b < 42 be natural numbers. Then a and b are different modulo n.
  Reader verdict: FAITHFUL
* kernel : Let n >= 42 with 5 a unit modulo n, and let z be a family of places of optional caps with Good z (the family can be infinite as a type, but the places are pairwise different). Let a be a vertex name and y in R^5 with T_s(y) = 0 for each valid cell s that has the vertex a (Inc z s a). Then y = c vx(a) for some real number c, where vx(a) is the listed vector of a.
  Reader verdict: FAITHFUL
* VE_sign : For n >= 7, each cell s and each residue i: T_s(VE_i) >= 0, and T_s(VE_i) = 0 if and only if s.1 = i or s.1 = i + 1.
  Reader verdict: FAITHFUL
* UE_sign : For n >= 7, each cell s and each residue i: T_s(UE_i) >= 0, and T_s(UE_i) = 0 if and only if s.2 = i or s.2 = i + 1.
  Reader verdict: FAITHFUL
* model : For n >= 7 and each family z of places (no other condition): for each valid cell s and each vertex a, T_s(vx(a)) >= 0, with equality if and only if Inc z s a.
  Reader verdict: FAITHFUL
* span_top : For n >= 42 and each family z of places, the vectors vx(a) of all vertices span R^5.
  Reader verdict: FAITHFUL
* height : For n >= 7, each family z of places and each vertex a, the last coordinate of vx(a) is positive.
  Reader verdict: FAITHFUL
* centre_hole : For each kind of cap and each place c, the cell c is in the hole of the cap of this kind at c (for each n != 0).
  Reader verdict: FAITHFUL
* hpoly : Let n >= 42 with 5 a unit modulo n, and Good z. Then the family vx is a homogeneous polytope in R^5: the vectors span R^5, some linear form is positive at all of them, and for each vertex a there is a linear form that is 0 at vx(a) and positive at vx(b) for all b != a.
  Reader verdict: FAITHFUL
* glue : Let n >= 42 with 5 a unit modulo n, and Good z. Let E be a real vector space of dimension 5, x a family of vectors of E and F a family of linear forms on E with the signs of the table at all valid cells (Rz z x F). Let o in E with F_s(o) > 0 for each valid cell s. Assume that for each i there is c > 0 with F_{t,r}(x(v_i)) = F_{t,r}(o) c A(t - i) for all valid (t, r), and that for each j there is c > 0 with F_{t,r}(x(u_j)) = F_{t,r}(o) c A(r - j) for all valid (t, r), where A(k) = cos(theta/2) - cos(ang k - theta/2). Then there are a linear bijection g from R^5 to E and numbers c_a > 0 with x_a = c_a g(vx(a)) for each vertex a.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4.Lnk

open PT4.Cap

open PT4.Cap.Ker (circle3 two_eq cap_kernel VE_sign UE_sign centre_hole)

namespace Ker

section

variable {n : ℕ} [NeZero n] {κ : Type}

/-! ### 3. Three valid cells in each row and column, and the kernel at a polygon vertex -/
omit [NeZero n] in
theorem small_ne (hn : 42 ≤ n) (a b : ℕ) (hab : a < b) (hb : b < 42) : ((a : ℕ) : ZMod n) ≠ ((b : ℕ) : ZMod n) := by
  intro h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

omit [NeZero n] in
/-- (9) three valid cells in each column: the rows j-1, j+2, j+5 of the linked caps D'(t,j), D'(t,j+3) -/
theorem col3 (hn : 42 ≤ n) (h5 : IsUnit (5 : ZMod n)) (z : κ → Cl n) (hz : Good z) (t : ZMod n) :
    ∃ r₁ r₂ r₃ : ZMod n, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ Valid z (t, r₁) ∧ Valid z (t, r₂) ∧ Valid z (t, r₃) := by
  have n3 : (3 : ZMod n) ≠ 0 := by simpa using nz (by omega) 3 (by norm_num) (by norm_num)
  have n6 : (6 : ZMod n) ≠ 0 := by simpa using nz (by omega) 6 (by norm_num) (by norm_num)
  obtain ⟨j, h1⟩ := col h5 31 t
  have h2 : t = 5 * (j + 3) + ((16 : ℕ) : ZMod n) := by rw [h1]; push_cast; ring
  have v1 := bd_valid hn z hz (.inl (3, j)) (t, j + ((-1 : ℤ) : ZMod n)) ⟨(0, -1), by simp [kd, fam, Kind.bd], by simpa [shift, ce, fam] using h1⟩
  have v2 := bd_valid hn z hz (.inl (3, j)) (t, j + ((2 : ℤ) : ZMod n)) ⟨(0, 2), by simp [kd, fam, Kind.bd], by simpa [shift, ce, fam] using h1⟩
  have v3 := bd_valid hn z hz (.inl (2, j + 3)) (t, j + 3 + ((2 : ℤ) : ZMod n)) ⟨(0, 2), by simp [kd, fam, Kind.bd], by simpa [shift, ce, fam] using h2⟩
  refine ⟨_, _, _, fun e => n3 ?_, fun e => n6 ?_, fun e => n3 ?_, v1, v2, v3⟩ <;> push_cast at e <;> linear_combination -e

omit [NeZero n] in
/-- (9) three valid cells in each row: the columns i-1, i+2, i+5 of the linked caps D(i,r), D(i+3,r) -/
theorem row3 (hn : 42 ≤ n) (z : κ → Cl n) (hz : Good z) (r : ZMod n) :
    ∃ t₁ t₂ t₃ : ZMod n, t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧ Valid z (t₁, r) ∧ Valid z (t₂, r) ∧ Valid z (t₃, r) := by
  have n3 : (3 : ZMod n) ≠ 0 := by simpa using nz (by omega) 3 (by norm_num) (by norm_num)
  have n6 : (6 : ZMod n) ≠ 0 := by simpa using nz (by omega) 6 (by norm_num) (by norm_num)
  have v1 := bd_valid hn z hz (.inl (0, r)) (5 * r + ((19 : ℕ) : ZMod n) + ((-1 : ℤ) : ZMod n), r) ⟨(-1, 0), by simp [kd, fam, Kind.bd], by simp [shift, ce, fam]⟩
  have v2 := bd_valid hn z hz (.inl (0, r)) (5 * r + ((19 : ℕ) : ZMod n) + ((2 : ℤ) : ZMod n), r) ⟨(2, 0), by simp [kd, fam, Kind.bd], by simp [shift, ce, fam]⟩
  have v3 := bd_valid hn z hz (.inl (1, r)) (5 * r + ((22 : ℕ) : ZMod n) + ((2 : ℤ) : ZMod n), r) ⟨(2, 0), by simp [kd, fam, Kind.bd], by simp [shift, ce, fam]⟩
  refine ⟨_, _, _, fun e => n3 ?_, fun e => n6 ?_, fun e => n3 ?_, v1, v2, v3⟩ <;> push_cast at e <;> linear_combination -e

theorem ve_kernel (hn : 42 ≤ n) (h5 : IsUnit (5 : ZMod n)) (z : κ → Cl n) (hz : Good z) (i : ZMod n) (x : E5)
    (h : ∀ s, Valid z s → (s.1 = i ∨ s.1 = i + 1) → T s x = 0) : ∃ c : ℝ, x = c • VE i := by
  have key : ∀ t : ZMod n, (t = i ∨ t = i + 1) → x 2 = 0 ∧ x 3 = 0 := by
    intro t ht
    obtain ⟨r₁, r₂, r₃, h12, h13, h23, v1, v2, v3⟩ := col3 hn h5 z hz t
    have f := fun r (hv : Valid z (t, r)) => h (t, r) hv ht
    simp only [T_apply] at f
    refine circle3 r₁ r₂ r₃ h12 h13 h23 0 (x 2) (x 3) (x 4 - Real.cos (ang t) * x 0 - Real.sin (ang t) * x 1) ?_ ?_ ?_
    · rw [add_zero]; linear_combination -(f r₁ v1)
    · rw [add_zero]; linear_combination -(f r₂ v2)
    · rw [add_zero]; linear_combination -(f r₃ v3)
  obtain ⟨z2, z3⟩ := key i (.inl rfl)
  have eq : ∀ t : ZMod n, (t = i ∨ t = i + 1) → x 4 = Real.cos (ang t) * x 0 + Real.sin (ang t) * x 1 := by
    intro t ht
    obtain ⟨r₁, _, _, _, _, _, v1, _, _⟩ := col3 hn h5 z hz t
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

theorem ue_kernel (hn : 42 ≤ n) (z : κ → Cl n) (hz : Good z) (j : ZMod n) (x : E5)
    (h : ∀ s, Valid z s → (s.2 = j ∨ s.2 = j + 1) → T s x = 0) : ∃ c : ℝ, x = c • UE j := by
  have key : ∀ r : ZMod n, (r = j ∨ r = j + 1) → x 0 = 0 ∧ x 1 = 0 := by
    intro r hr
    obtain ⟨t₁, t₂, t₃, h12, h13, h23, v1, v2, v3⟩ := row3 hn z hz r
    have f := fun t (hv : Valid z (t, r)) => h (t, r) hv hr
    simp only [T_apply] at f
    refine circle3 t₁ t₂ t₃ h12 h13 h23 0 (x 0) (x 1) (x 4 - Real.cos (ang r) * x 2 - Real.sin (ang r) * x 3) ?_ ?_ ?_
    · rw [add_zero]; linear_combination -(f t₁ v1)
    · rw [add_zero]; linear_combination -(f t₂ v2)
    · rw [add_zero]; linear_combination -(f t₃ v3)
  obtain ⟨z0, z1⟩ := key j (.inl rfl)
  have eq : ∀ r : ZMod n, (r = j ∨ r = j + 1) → x 4 = Real.cos (ang r) * x 2 + Real.sin (ang r) * x 3 := by
    intro r hr
    obtain ⟨t₁, _, _, _, _, _, v1, _, _⟩ := row3 hn z hz r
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

end

end Ker

section Kernel

variable {n : ℕ} [NeZero n] {κ : Type}

/-- **(2.2) Kernel lemma.** The forms of the valid cells at a vertex determine the vertex up to a factor. -/
theorem kernel (hn : 42 ≤ n) (h5 : IsUnit (5 : ZMod n)) (z : κ → Cl n) (hz : Good z) (a : Vx n κ) (x : E5)
    (h : ∀ s, Valid z s → Inc z s a → T s x = 0) : ∃ c : ℝ, x = c • vx z a := by
  rcases a with (i | j) | c
  · exact Ker.ve_kernel hn h5 z hz i x h
  · exact Ker.ue_kernel hn z hz j x h
  · exact Ker.cap_kernel (by omega) (kd c) (ce z c) x fun e he =>
      h _ (bd_valid hn z hz c _ ⟨e, he, rfl⟩) ⟨e, he, rfl⟩

end Kernel

namespace Ker

section

variable {n : ℕ} [NeZero n] {κ : Type}

theorem VE_sign (hn : 7 ≤ n) (s : Cl n) (i : ZMod n) : 0 ≤ T s (VE i) ∧ (T s (VE i) = 0 ↔ s.1 = i ∨ s.1 = i + 1) := PT4.Cap.Ker.VE_sign hn s i

theorem UE_sign (hn : 7 ≤ n) (s : Cl n) (i : ZMod n) : 0 ≤ T s (UE i) ∧ (T s (UE i) = 0 ↔ s.2 = i ∨ s.2 = i + 1) := PT4.Cap.Ker.UE_sign hn s i

/-- (2.1) the forms of the valid cells and the listed vectors realize the table -/
theorem model (hn : 7 ≤ n) (z : κ → Cl n) : Rz z (vx z) (fun s => T s) := by
  intro s hs a
  rcases a with (i | j) | c
  · exact VE_sign hn s i
  · exact UE_sign hn s j
  · obtain ⟨_, h2, h3⟩ := cap_sign hn (kd c) (ce z c) s
    show 0 ≤ T s (cap (kd c) (ce z c)) ∧ (T s (cap (kd c) (ce z c)) = 0 ↔ InBd (kd c) (ce z c) s)
    by_cases b : InBd (kd c) (ce z c) s
    · exact ⟨(h2 b).ge, fun _ => b, h2⟩
    · have hp := h3 (hs c) b
      exact ⟨hp.le, fun e => absurd e hp.ne', fun e => absurd e b⟩

/-! ### 5. Span, height, different labels -/
theorem span_top (hn : 42 ≤ n) (z : κ → Cl n) : Submodule.span ℝ (Set.range (vx z)) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have hf0 : ∀ a, f (vx z a) = 0 := fun a => hle (Submodule.subset_span ⟨a, rfl⟩)
  have hC2 := (level_pos (n := n) (by omega)).2.2.2.2
  have fx : ∀ x : E5, f x = x 0 * f (Pi.single 0 1) + x 1 * f (Pi.single 1 1) + x 2 * f (Pi.single 2 1) + x 3 * f (Pi.single 3 1) + x 4 * f (Pi.single 4 1) := by
    intro x
    have hx : x = x 0 • (Pi.single 0 1 : E5) + x 1 • (Pi.single 1 1 : E5) + x 2 • (Pi.single 2 1 : E5) + x 3 • (Pi.single 3 1 : E5) + x 4 • (Pi.single 4 1 : E5) := by
      funext k
      fin_cases k <;> simp
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, smul_eq_mul]
  have d01 : ((0 : ℕ) : ZMod n) ≠ ((1 : ℕ) : ZMod n) := small_ne hn 0 1 (by norm_num) (by norm_num)
  have d02 : ((0 : ℕ) : ZMod n) ≠ ((2 : ℕ) : ZMod n) := small_ne hn 0 2 (by norm_num) (by norm_num)
  have d12 : ((1 : ℕ) : ZMod n) ≠ ((2 : ℕ) : ZMod n) := small_ne hn 1 2 (by norm_num) (by norm_num)
  have ev : ∀ i : ZMod n, f (Pi.single 0 1) * Real.cos (ang i + th n / 2) + f (Pi.single 1 1) * Real.sin (ang i + th n / 2) = -(Real.cos (th n / 2) * f (Pi.single 4 1)) := by
    intro i
    have h := hf0 (.inl (.inl i))
    rw [fx] at h
    simp [vx, VE] at h
    linear_combination h
  have eu : ∀ i : ZMod n, f (Pi.single 2 1) * Real.cos (ang i + th n / 2) + f (Pi.single 3 1) * Real.sin (ang i + th n / 2) = -(Real.cos (th n / 2) * f (Pi.single 4 1)) := by
    intro i
    have h := hf0 (.inl (.inr i))
    rw [fx] at h
    simp [vx, UE] at h
    linear_combination h
  obtain ⟨f0, f1⟩ := circle3 _ _ _ d01 d02 d12 _ _ _ _ (ev _) (ev _) (ev _)
  obtain ⟨f2, f3⟩ := circle3 _ _ _ d01 d02 d12 _ _ _ _ (eu _) (eu _) (eu _)
  have f4 : f (Pi.single 4 1) = 0 := by
    have h := ev 0
    rw [f0, f1] at h
    have h' : Real.cos (th n / 2) * f (Pi.single 4 1) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h').resolve_left hC2.ne'
  refine hf (LinearMap.ext fun x => ?_)
  rw [LinearMap.zero_apply]
  exact (fx _).trans (by rw [f0, f1, f2, f3, f4]; ring)

theorem height (hn : 7 ≤ n) (z : κ → Cl n) (a : Vx n κ) : 0 < vx z a 4 := by
  obtain ⟨hp, hpq, hQ, hC, hC2⟩ := level_pos hn
  have hq : 0 < q n := hp.trans hpq
  have hcap : ∀ (k : Kind) (c : Cl n), 0 < cap k c 4 := by
    intro k c
    cases k
    · have e : cap Kind.D c 4 = p n * Real.cos (th n / 2) + Q n * Real.cos (th n) := by simp [cap, VE, UC]
      rw [e]; positivity
    · have e : cap Kind.D' c 4 = Q n * Real.cos (th n) + p n * Real.cos (th n / 2) := by simp [cap, VC, UE]
      rw [e]; positivity
    · have e : cap Kind.X c 4 = p n * Real.cos (th n) + q n * Real.cos (th n) := by simp [cap, VC, UC]
      rw [e]; positivity
    · have e : cap Kind.X' c 4 = q n * Real.cos (th n) + p n * Real.cos (th n) := by simp [cap, VC, UC]
      rw [e]; positivity
    · have e : cap Kind.O c 4 = Real.cos (th n) + Real.cos (th n) + p n := by simp [cap, VC, UC, ctr]
      rw [e]; positivity
  rcases a with (i | j) | c
  · show 0 < VE i 4
    simpa [VE] using hC2
  · show 0 < UE j 4
    simpa [UE] using hC2
  · exact hcap _ _

omit [NeZero n] in
theorem centre_hole (k : Kind) (c : Cl n) : InHole k c c := PT4.Cap.Ker.centre_hole k c

/-- two listed vectors on one ray have the same label -/
theorem label (hn : 42 ≤ n) (z : κ → Cl n) (hz : Good z) (a b : Vx n κ) (c : ℝ) (hc : 0 < c) (h : vx z b = c • vx z a) : b = a := by
  have hn7 : 7 ≤ n := by omega
  have hT : ∀ s : Cl n, T s (vx z b) = c * T s (vx z a) := fun s => by rw [h, map_smul, smul_eq_mul]
  have cs : ∀ d : Cp n κ, T (ce z d) (vx z (.inr d)) < 0 := fun d => (cap_sign hn7 (kd d) (ce z d) (ce z d)).1 (centre_hole _ _)
  have two : (2 : ZMod n) ≠ 0 := by
    have := small_ne hn 0 2 (by norm_num) (by norm_num)
    intro e; apply this; push_cast; exact e.symm
  have poly : ∀ i i' : ZMod n, (∀ t : ZMod n, (t = i ∨ t = i + 1) ↔ (t = i' ∨ t = i' + 1)) → i = i' := by
    intro i i' ht
    rcases (ht i).1 (.inl rfl) with e | e
    · exact e
    · rcases (ht (i + 1)).1 (.inr rfl) with e' | e'
      · exfalso; apply two
        rw [e] at e'
        linear_combination e'
      · exact add_right_cancel e'
  have circ : ∀ i : ZMod n, Real.sin (ang i + th n / 2) ^ 2 + Real.cos (ang i + th n / 2) ^ 2 = 1 := fun i => Real.sin_sq_add_cos_sq _
  rcases a with (i | j) | d <;> rcases b with (i' | j') | d'
  · have : i' = i := poly i' i fun t => by
      have h1 := (VE_sign hn7 (t, 0) i).2
      have h2 := (VE_sign hn7 (t, 0) i').2
      have h4 : T (t, 0) (VE i') = c * T (t, 0) (VE i) := hT (t, 0)
      rw [← h1, ← h2, h4, mul_eq_zero]
      exact ⟨fun h => h.resolve_left hc.ne', .inr⟩
    rw [this]
  · exfalso
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp [vx, VE, UE, hc.ne'] at e0 e1
    have := circ i
    rw [e0, e1] at this
    norm_num at this
  · exfalso
    have h1 := cs d'
    rw [hT] at h1
    have h2 : 0 ≤ T (ce z d') (vx z (.inl (.inl i))) := (VE_sign hn7 _ i).1
    nlinarith
  · exfalso
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp [vx, VE, UE] at e0 e1
    have := circ i'
    rw [e0, e1] at this
    norm_num at this
  · have : j' = j := poly j' j fun t => by
      have h1 := (UE_sign hn7 (0, t) j).2
      have h2 := (UE_sign hn7 (0, t) j').2
      have h4 : T (0, t) (UE j') = c * T (0, t) (UE j) := hT (0, t)
      rw [← h1, ← h2, h4, mul_eq_zero]
      exact ⟨fun h => h.resolve_left hc.ne', .inr⟩
    rw [this]
  · exfalso
    have h1 := cs d'
    rw [hT] at h1
    have h2 : 0 ≤ T (ce z d') (vx z (.inl (.inr j))) := (UE_sign hn7 _ j).1
    nlinarith
  · exfalso
    have h1 := cs d
    have h2 : 0 ≤ T (ce z d) (vx z (.inl (.inl i'))) := (VE_sign hn7 _ i').1
    rw [hT] at h2
    nlinarith
  · exfalso
    have h1 := cs d
    have h2 : 0 ≤ T (ce z d) (vx z (.inl (.inr j'))) := (UE_sign hn7 _ j').1
    rw [hT] at h2
    nlinarith
  · have h1 : T (ce z d) (cap (kd d') (ce z d')) < 0 := by
      have h2 : T (ce z d) (vx z (.inr d')) < 0 := by rw [hT]; exact mul_neg_of_pos_of_neg hc (cs d)
      exact h2
    have h2 : InHole (kd d') (ce z d') (ce z d) := by
      obtain ⟨_, k2, k3⟩ := cap_sign hn7 (kd d') (ce z d') (ce z d)
      by_contra k
      by_cases k' : InBd (kd d') (ce z d') (ce z d)
      · linarith [k2 k']
      · linarith [k3 k k']
    rw [hole_inj hn z hz d' d _ h2 (centre_hole _ _)]

end

end Ker

section Kernel

variable {n : ℕ} [NeZero n] {κ : Type}

/-- **(2.3)** The family is a homogeneous polytope: the vectors span R^5, the height is positive, and each vector has a form that is 0 there and positive at all others. -/
theorem hpoly (hn : 42 ≤ n) (h5 : IsUnit (5 : ZMod n)) (z : κ → Cl n) (hz : Good z) : PU6.HPoly (vx z) := by
  classical
  refine ⟨Ker.span_top hn z, ⟨LinearMap.proj 4, fun a => Ker.height (by omega) z a⟩, fun a => ?_⟩
  have hM := Ker.model (n := n) (by omega) z
  let S : Finset (Cl n) := Finset.univ.filter fun s => Valid z s ∧ Inc z s a
  have hS : ∀ s, s ∈ S ↔ Valid z s ∧ Inc z s a := fun s => by simp [S]
  refine ⟨∑ s ∈ S, T s, ?_, fun b hb => ?_⟩
  · rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun s hs => ((hM s ((hS s).1 hs).1 a).2).2 ((hS s).1 hs).2
  · rw [LinearMap.sum_apply]
    have nn : ∀ s ∈ S, 0 ≤ T s (vx z b) := fun s hs => (hM s ((hS s).1 hs).1 b).1
    refine lt_of_le_of_ne (Finset.sum_nonneg nn) fun h0 => hb ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg nn).1 h0.symm
    obtain ⟨c, hc⟩ := kernel hn h5 z hz a (vx z b) fun s hv hi => h1 s ((hS s).2 ⟨hv, hi⟩)
    have ha := Ker.height (n := n) (by omega) z a
    have hb' := Ker.height (n := n) (by omega) z b
    have h4 : vx z b 4 = c * vx z a 4 := by rw [hc]; rfl
    have hcp : 0 < c := by
      rw [h4] at hb'
      exact (mul_pos_iff_of_pos_right ha).1 hb'
    exact Ker.label hn z hz a b c hcp hc

end Kernel

section

variable {n : ℕ} [NeZero n] {κ : Type}

/-- the forms of the valid cells separate the points of the model space -/
theorem forms_sep (hn : 42 ≤ n) (h5 : IsUnit (5 : ZMod n)) (z : κ → Cl n) (hz : Good z) (y : E5) (h0 : ∀ s, Valid z s → T s y = 0) : y = 0 := by
  obtain ⟨c0, e0⟩ := kernel hn h5 z hz (.inl (.inl 0)) y (fun s hs _ => h0 s hs)
  obtain ⟨c1, e1⟩ := kernel hn h5 z hz (.inl (.inr 0)) y (fun s hs _ => h0 s hs)
  -- y is a multiple of v_0 = (*, *, 0, 0, cos x) and of u_0 = (0, 0, *, *, cos x)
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

theorem glue (hn : 42 ≤ n) (h5 : IsUnit (5 : ZMod n)) (z : κ → Cl n) (hz : Good z) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hd : finrank ℝ E = 5) (x : Vx n κ → E) (F : Cl n → Dual ℝ E) (H : Rz z x F) (o : E) (o3 : ∀ s, Valid z s → 0 < F s o)
    (hV : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ t r, Valid z (t, r) → F (t, r) (x (.inl (.inl i))) = F (t, r) o * (c * A (t - i)))
    (hU : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ r t, Valid z (t, r) → F (t, r) (x (.inl (.inr j))) = F (t, r) o * (c * A (r - j))) :
    ∃ (g : E5 ≃ₗ[ℝ] E) (c : Vx n κ → ℝ), ∀ a, 0 < c a ∧ x a = c a • g (vx z a) := by
  have h7 : 7 ≤ n := by omega
  obtain ⟨Y1, Y2, hY⟩ := two_vec h7 (G := fun t r => F (t, r)) (ok := fun t r => Valid z (t, r)) (fun i => x (.inl (.inl i))) o hV
  obtain ⟨Z1, Z2, hZ⟩ := two_vec h7 (G := fun r t => F (t, r)) (ok := fun r t => Valid z (t, r)) (fun j => x (.inl (.inr j))) o hU
  obtain ⟨g, hg⟩ : ∃ g : E5 →ₗ[ℝ] E, ∀ y, g y = y 0 • Y1 + y 1 • Y2 + y 2 • Z1 + y 3 • Z2 + y 4 • o :=
    ⟨(LinearMap.proj 0 : E5 →ₗ[ℝ] ℝ).smulRight Y1 + (LinearMap.proj 1 : E5 →ₗ[ℝ] ℝ).smulRight Y2 + (LinearMap.proj 2 : E5 →ₗ[ℝ] ℝ).smulRight Z1 +
      (LinearMap.proj 3 : E5 →ₗ[ℝ] ℝ).smulRight Z2 + (LinearMap.proj 4 : E5 →ₗ[ℝ] ℝ).smulRight o, fun y => by simp⟩
  have key : ∀ s, Valid z s → ∀ y, F s (g y) = F s o * T s y := by
    rintro ⟨t, r⟩ hs y
    have a1 := hY t r hs
    have a2 := hZ r t hs
    rw [hg, T_apply]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [a1.1, a1.2, a2.1, a2.2]; ring
  have inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    refine forms_sep hn h5 z hz y (fun s hs => ?_)
    have := key s hs y
    rw [hy, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (o3 s hs).ne'
  let g' : E5 ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveOfFinrankEq g inj (by rw [hd]; simp)
  have hg' : ∀ y, g' y = g y := fun y => rfl
  have main : ∀ a, ∃ c : ℝ, 0 < c ∧ x a = c • g' (vx z a) := by
    intro a
    obtain ⟨y, hy⟩ : ∃ y, g' y = x a := g'.surjective _
    have h1 : ∀ s, Valid z s → F s (x a) = F s o * T s y := fun s hs => by rw [← hy, hg', key s hs]
    obtain ⟨c, hc⟩ := kernel hn h5 z hz a y (fun s hs hi => by
      have a1 := (H s hs a).2.2 hi
      rw [h1 s hs] at a1
      exact (mul_eq_zero.1 a1).resolve_left (o3 s hs).ne')
    refine ⟨c, ?_, by rw [← hy, hc, map_smul]⟩
    -- a valid cell that does not carry a
    obtain ⟨s, hs, hi⟩ : ∃ s, Valid z s ∧ ¬ Inc z s a := by
      by_contra hcon
      push Not at hcon
      obtain ⟨l, hl⟩ := (hpoly hn h5 z hz).pos
      have := hl a
      rw [forms_sep hn h5 z hz (vx z a) (fun s hs => (Ker.model h7 z s hs a).2.2 (hcon s hs)), map_zero] at this
      exact lt_irrefl _ this
    have p1 := lt_of_le_of_ne (H s hs a).1 (fun e => hi ((H s hs a).2.1 e.symm))
    have p2 := lt_of_le_of_ne (Ker.model h7 z s hs a).1 (fun e => hi ((Ker.model h7 z s hs a).2.1 e.symm))
    rw [h1 s hs, hc, map_smul, smul_eq_mul] at p1
    have p3 : 0 < c * T s (vx z a) := (mul_pos_iff_of_pos_left (o3 s hs)).1 p1
    exact (mul_pos_iff_of_pos_right p2).1 p3
  choose c hc using main
  exact ⟨g', c, hc⟩

end

end PT4.Lnk
