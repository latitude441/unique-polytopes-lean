/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagCounterexample.Fac

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file prepares the count of the facets of P(a,b) for Proposition 12.7 of the paper Projectively unique polytopes in every dimension at least four: their number and their fields of realization.

Objects. a, b are natural numbers, N1 = 17a+1, M1 = 14b+1, n = N1 + 101, m = M1 + 101. pt(t) = (t, t^2). A_n is the polygon with the vertices pt(0), ..., pt(n-1), and sv_t(p) >= 0 (t = 0, ..., n-1) are its n side inequalities: sv_t(p) = p_2 - (2t+1)*p_1 + t(t+1) for t+1 < n, and the last one is (n-1)*p_1 - p_2. A_m is defined in the same way. For p, q in R^2 and e in R^5 put T(p,q,e) = e_0 + p_1*e_1 + p_2*e_2 + q_1*e_3 + q_2*e_4.
A cap is a function F(x,z) = la*(x-c)^2 + mu*(z-d)^2 - rho with la, mu > 0; its vector consists of its coefficients at 1, x, x^2, z, z^2. The polytope P(a,b) has these vertices (as vectors of R^5): the n sides of A_n, the m sides of A_m, the caps of the host (the four families of domino caps, the caps X and X', and three level caps) and the 6ab gadget caps. The gadget cap (i,j,k), 0 <= i < a, 0 <= j < b, 0 <= k < 6, is Pr_k(x - 12 - 17i, z - 6 - 14j), where Pr_0, ..., Pr_5 are six explicit quadratic functions with integer coefficients. A cell (t,r) is valid if all caps are >= 0 at (t,r), and a cap has (t,r) in its rim if it is 0 there. The seven special points of each copy are points inside a side of A_n (at the fraction sn/20 of the side, sn in {2,5,8,12,18,18,4}) together with a vertex of A_m.

nA_eq, mB_eq. n = 17a + 102 and m = 14b + 102.

ncard_split. A subset of a disjoint union of three finite sets has as many elements as its three parts together.

Sides at a point (edge_side, sides_le1, sides_0, sides_le2). A point inside a side of the polygon is on exactly this side: the value of another side inequality is a proper mean of two values >= 0 that are not both 0. A point inside the polygon is on no side, and a vertex is on two sides. So each point of the polygon is on at most two sides, and on at most one if it is not a vertex.

ell_box. Let Pr_k(x,z) <= 0. The bounds -11 < x < 6 are out_box. For the bounds of z we use posx: la*x^2 + mu*z^2 + p*x + q*z + s > 0 if mu > 0, (x - x0)*(la*(x + x0) + p) >= 0 and q^2 < 4*mu*(la*x0^2 + p*x0 + s). Apply it with x and z exchanged and with x0 = -11/2 and x0 = 17/2. The conditions are inequalities between the integer coefficients of the six functions, and they are checked for each k (tabA2).

in_ell. For p in A_n we have p_2 >= p_1^2. So T(p,q,cap) = F(p_1,q_1) + la*(p_2 - p_1^2) + mu*(q_2 - q_1^2) >= F(p_1,q_1), and a zero of T gives F(p_1,q_1) <= 0.

same_copy. If caps of the copies (i,j) and (i',j') are <= 0 at a common point, then the boxes of ell_box, moved by 17i and 14j, meet. These boxes have the widths 17 and 14, so i = i' and j = j'.

PP_strict. A point of A_n that is not a vertex has p_2 > p_1^2.

big_alone. Let p in A_n and q in A_m be not both vertices, and let T(p,q,.) be 0 at a host cap that is not a domino cap. By PP_strict this cap is < 0 at (p_1,q_1). The regions where the caps X, X' and the three level caps are negative lie in boxes that are pairwise disjoint and outside x < N1, z < M1 (big_box, ib_sep, ib_out). The gadget caps are <= 0 only inside x < N1, z < M1. So T(p,q,.) is not 0 at any gadget cap and at any other host cap that is not a domino cap.

det_zero. If (1-s)*A + s*B = 0 and (1-s)*A' + s*B' = 0 with s < 1, then (1-s)*(A*B' - B*A') = B'*0 - B*0 = 0, so A*B' = B*A'.

edge_row. Let two different caps k, k' of one copy have the value 0 at a point (p,q), where p is inside a side of A_n at the fraction s and q = pt(r). If the side joins pt(c) and pt(c+1), then (1-s)*F(c,r) + s*F(c+1,r) = 0 for both caps. Both values cannot be 0, since a gadget cap has no two neighbouring rim cells (tabZ, a finite table). So the two values have opposite signs, and one of them is negative. So the cell is in the small box of the copy, and only finitely many positions are left. By det_zero the two caps satisfy F(c,r)*F'(c+1,r) = F(c+1,r)*F'(c,r). The finite table tabE says that this occurs only at the seven special points, and tabS gives the fraction s = sn/20. The closing side from pt(0) to pt(n-1) does not occur: all gadget caps are positive at its ends.
edge_col. The same for a point inside a side of A_m and a vertex of A_n. The table tabF says that this never occurs.

classify. Let Z be a face of P(a,b) that is not the whole vertex set and is maximal among such faces. By point_of there are p in A_n and q in A_m such that T(p,q,.) is >= 0 at all vertices, with the value 0 exactly at the vertices in Z.
Case 1: Z contains a domino cap. By host_facet there is a valid cell whose vertex set contains Z. The vertex set of a valid cell is a face (face_cell), and it is not the whole set (inc_ne_univ: it does not contain the side number t+1). As Z is maximal, Z is this set.
Case 2: Z contains no domino cap, and p = pt(t), q = pt(r). Then all caps are >= 0 at (t,r), so the cell is valid, and Z is its vertex set (form_val).
Case 3: Z contains no domino cap, and p or q is not a vertex. By ncard_split |Z| is the sum of the number of sides at p, the number of sides at q and the number of caps in Z. By big_alone and same_copy two different caps in Z are gadget caps of one copy. By no3 no three gadget caps of one copy are <= 0 at a common point. So Z has at most two caps. If Z has at most one cap, then |Z| <= (2 + 1) + 1 = 4. Let Z have two caps. If p is a vertex and q is inside a side, this contradicts edge_col. If p is inside a side and q is a vertex, then by edge_row (p,q) is a special point, and Z is the vertex set of this special point (spec_val). If p and q are both inside sides, |Z| <= 1 + 1 + 2. If p or q is inside its polygon, |Z| <= 0 + 2 + 2. So |Z| <= 4 in all remaining cases.

=== STATEMENTS
* ncard_split : Let A, B, C be finite types and Z a subset of the disjoint union of A, B and C. Then the number of elements of Z is the number of its elements from A plus the number of its elements from B plus the number of its elements from C.
  Reader verdict: FAITHFUL
* nA_eq : For every natural number a, the number of columns for N1 = 17a+1 and no further columns is 17a + 102.
  Reader verdict: FAITHFUL
* mB_eq : For every natural number b, the number of rows for M1 = 14b+1 is 14b + 102.
  Reader verdict: FAITHFUL
* ell_box : For each k in {0, ..., 5} and all real x, z: if Pr_k(x,z) <= 0, then -11 < x < 6 and -11/2 < z < 17/2. Here Pr_k(x,z) = al*x^2 + be*z^2 + p*x + q*z + s with (al,be,p,q,s) = (17,78,201,-612,1444), (19,81,39,-1047,3212), (7,8,-41,30,52), (18,5,84,19,66), (120,289,-240,-1141,12), (40,21,0,-105,-4) for k = 0, ..., 5.
  Reader verdict: FAITHFUL
* det_zero : For real A, B, A', B', s with s < 1: if (1-s)*A + s*B = 0 and (1-s)*A' + s*B' = 0, then A*B' = B*A'.
  Reader verdict: FAITHFUL
* classify : Let a, b be natural numbers and Z a set of vertices of P(a,b) that is a face (the zero set of a valid affine inequality), is not the set of all vertices, and is maximal: every face Z' that contains Z is Z or the set of all vertices. Then one of the following holds. (1) There is a valid cell (t,r) (every cap of the host and every gadget cap is >= 0 at it) such that Z consists of the sides i of the first polygon with t = i or t = i+1 modulo n, the sides j of the second polygon with r = j or r = j+1 modulo m, and the caps that are 0 at (t,r). (2) There is a special point s = (i,j,v), 0 <= i < a, 0 <= j < b, 0 <= v < 7, such that Z consists of the side k(s) of the first polygon, the sides r(s) - 1 and r(s) of the second polygon and the two gadget caps of the copy (i,j) that belong to s. (3) Z has at most 4 elements. The statement is an alternative; it does not say that the sets in (1) and (2) are facets.
  Reader verdict: FAITHFUL
-/

open Module PT4.Red PT4.Arith Topology

namespace PT4.Acn

/-! ## 1. Number of sides at a point -/

theorem edge_side {n a b s : ℕ} (hn : 3 ≤ n) (hab : Adj n a b) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < 1) (hs : s < n) (h : sv n s (mx θ (pt a) (pt b)) = 0) :
    (s = a ∧ b = a + 1) ∨ (s = b ∧ a = 0 ∧ b + 1 = n) := by
  obtain ⟨k1, k2, k3⟩ := adj_lt hn hab
  have A := sv_pt k1 hs
  have B := sv_pt k2 hs
  rw [sv_mx] at h
  have A1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ) A.1
  have B1 := mul_nonneg t0.le B.1
  have a1 := A.2.1 ((mul_eq_zero.1 (le_antisymm (by linarith) A1)).resolve_left (by linarith))
  have b1 := B.2.1 ((mul_eq_zero.1 (le_antisymm (by linarith) B1)).resolve_left t0.ne')
  unfold Adj at hab
  split_ifs at a1 b1 <;> omega

theorem sides_le1 {n a b : ℕ} [NeZero n] (hn : 3 ≤ n) (hab : Adj n a b) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < 1) : {i : ZMod n | sv n i.val (mx θ (pt a) (pt b)) = 0}.ncard ≤ 1 := by
  rw [Set.ncard_le_one_iff]
  intro i j hi hj
  have h1 := edge_side hn hab t0 t1 (ZMod.val_lt i) hi
  have h2 := edge_side hn hab t0 t1 (ZMod.val_lt j) hj
  exact ZMod.val_injective n (by omega)

theorem sides_0 {n : ℕ} [NeZero n] {p : ℝ × ℝ} (h : ∀ t < n, 0 < sv n t p) : {i : ZMod n | sv n i.val p = 0}.ncard = 0 := by
  have : {i : ZMod n | sv n i.val p = 0} = ∅ := Set.eq_empty_of_forall_notMem fun i hi => (h _ (ZMod.val_lt i)).ne' hi
  rw [this, Set.ncard_empty]

theorem sides_le2 {n : ℕ} [NeZero n] (hn : 3 ≤ n) {p : ℝ × ℝ} (hp : PP n p) : {i : ZMod n | sv n i.val p = 0}.ncard ≤ 2 := by
  rcases PP_cases hn hp with ⟨t, ht, rfl⟩ | ⟨a, b, θ, hab, t0, t1, rfl⟩ | hi
  · by_contra hc
    rw [not_le, Set.two_lt_ncard_iff] at hc
    obtain ⟨i, j, k, h1, h2, h3, h12, h13, h23⟩ := hc
    have l1 := ZMod.val_lt i
    have l2 := ZMod.val_lt j
    have l3 := ZMod.val_lt k
    have v12 : i.val ≠ j.val := fun h => h12 (ZMod.val_injective n h)
    have v13 : i.val ≠ k.val := fun h => h13 (ZMod.val_injective n h)
    have v23 : j.val ≠ k.val := fun h => h23 (ZMod.val_injective n h)
    have a1 := (sv_pt ht l1).2.1 h1
    have a2 := (sv_pt ht l2).2.1 h2
    have a3 := (sv_pt ht l3).2.1 h3
    split_ifs at a1 a2 a3 <;> omega
  · exact (sides_le1 hn hab t0 t1).trans (by norm_num)
  · rw [sides_0 hi]; norm_num

theorem ncard_split {α β γ : Type} [Finite α] [Finite β] [Finite γ] (Z : Set (α ⊕ β ⊕ γ)) :
    Z.ncard = {i | Sum.inl i ∈ Z}.ncard + ({j | Sum.inr (Sum.inl j) ∈ Z}.ncard + {c | Sum.inr (Sum.inr c) ∈ Z}.ncard) := by
  have two : ∀ {α β : Type} [Finite α] [Finite β] (Z : Set (α ⊕ β)), Z.ncard = {i | Sum.inl i ∈ Z}.ncard + {j | Sum.inr j ∈ Z}.ncard := by
    intro α β _ _ Z
    have e : Z = Sum.inl '' {i | Sum.inl i ∈ Z} ∪ Sum.inr '' {j | Sum.inr j ∈ Z} := by
      ext v; rcases v with v | v <;> simp
    conv_lhs => rw [e]
    rw [Set.ncard_union_eq (Set.disjoint_left.2 (by rintro _ ⟨i, -, rfl⟩ ⟨j, -, h⟩; cases h)) (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_image_of_injective _ Sum.inr_injective]
  rw [two Z, two {v | Sum.inr v ∈ Z}]; rfl

/-! ## 2. Gadget caps at a point -/

section
variable {a b : ℕ}

theorem nA_eq (a : ℕ) : nn (17 * a + 1) ∅ = 17 * a + 102 := by simp only [nn, Finset.card_empty]
theorem mB_eq (b : ℕ) : mm (14 * b + 1) = 14 * b + 102 := by simp only [mm]

theorem tabA2 : ∀ κ : Fin 6, 0 ≤ 17 * co κ 1 + co κ 3 ∧ -11 * co κ 1 + co κ 3 ≤ 0 ∧ co κ 2 ^ 2 < co κ 0 * (289 * co κ 1 + 34 * co κ 3 + 4 * co κ 4) ∧ co κ 2 ^ 2 < co κ 0 * (121 * co κ 1 - 22 * co κ 3 + 4 * co κ 4) := by
  decide +kernel

/-- the ellipses are in the open box (-11, 6) x (-11/2, 17/2) -/
theorem ell_box (κ : Fin 6) {x z : ℝ} (h : Pr κ x z ≤ 0) : -11 < x ∧ x < 6 ∧ -(11 / 2) < z ∧ z < 17 / 2 := by
  obtain ⟨c0, c1⟩ := co_pos κ
  obtain ⟨t1, t2, t3, t4⟩ := tabA2 κ
  have t1' : (0 : ℝ) ≤ 17 * co κ 1 + co κ 3 := by exact_mod_cast t1
  have t2' : -11 * (co κ 1 : ℝ) + co κ 3 ≤ 0 := by exact_mod_cast t2
  have t3' : (co κ 2 : ℝ) ^ 2 < co κ 0 * (289 * co κ 1 + 34 * co κ 3 + 4 * co κ 4) := by exact_mod_cast t3
  have t4' : (co κ 2 : ℝ) ^ 2 < co κ 0 * (121 * co κ 1 - 22 * co κ 3 + 4 * co κ 4) := by exact_mod_cast t4
  refine ⟨lt_of_not_ge fun q => absurd (out_box κ x z (Or.inl q)) (not_lt.2 h), lt_of_not_ge fun q => absurd (out_box κ x z (Or.inr (Or.inl q))) (not_lt.2 h), lt_of_not_ge fun q => ?_, lt_of_not_ge fun q => ?_⟩
  · refine absurd ?_ (not_lt.2 h)
    have := posx (la := (co κ 1 : ℝ)) (mu := co κ 0) (p := co κ 3) (q := co κ 2) (s := co κ 4) (x0 := -(11 / 2)) (x := z) (z := x) c0
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by
        have := mul_le_mul_of_nonneg_left (by linarith : z + -(11 / 2) ≤ -11) c1.le
        linarith)) (by linarith)
    unfold Pr; linarith
  · refine absurd ?_ (not_lt.2 h)
    have := posx (la := (co κ 1 : ℝ)) (mu := co κ 0) (p := co κ 3) (q := co κ 2) (s := co κ 4) (x0 := 17 / 2) (x := z) (z := x) c0
      (mul_nonneg (by linarith) (by
        have := mul_le_mul_of_nonneg_left (by linarith : 17 ≤ z + 17 / 2) c1.le
        linarith)) (by linarith)
    unfold Pr; linarith

theorem in_ell (g : Gi a b) {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) {p q : ℝ × ℝ} (hp : PP n p) (hq : PP m q) (h : T p q (gad a b g).vec = 0) :
    Pr g.2.2 (p.1 - (12 + 17 * (g.1 : ℕ))) (q.1 - (6 + 14 * (g.2.1 : ℕ))) ≤ 0 := by
  unfold gad at h
  rw [mk_T] at h
  obtain ⟨c0, c1⟩ := co_pos g.2.2
  have h1 := mul_nonneg c0.le (sub_nonneg.2 (PP_par hn hp))
  have h2 := mul_nonneg c1.le (sub_nonneg.2 (PP_par hm hq))
  linarith

theorem same_copy (g g' : Gi a b) {x z : ℝ} (h : Pr g.2.2 (x - (12 + 17 * (g.1 : ℕ))) (z - (6 + 14 * (g.2.1 : ℕ))) ≤ 0)
    (h' : Pr g'.2.2 (x - (12 + 17 * (g'.1 : ℕ))) (z - (6 + 14 * (g'.2.1 : ℕ))) ≤ 0) : g.1 = g'.1 ∧ g.2.1 = g'.2.1 := by
  obtain ⟨a1, a2, a3, a4⟩ := ell_box _ h
  obtain ⟨b1, b2, b3, b4⟩ := ell_box _ h'
  have c1 : ((g.1 : ℕ) : ℝ) < (g'.1 : ℕ) + 1 := by linarith
  have c2 : ((g'.1 : ℕ) : ℝ) < (g.1 : ℕ) + 1 := by linarith
  have c3 : ((g.2.1 : ℕ) : ℝ) < (g'.2.1 : ℕ) + 1 := by linarith
  have c4 : ((g'.2.1 : ℕ) : ℝ) < (g.2.1 : ℕ) + 1 := by linarith
  have d1 : (g.1 : ℕ) < (g'.1 : ℕ) + 1 := by exact_mod_cast c1
  have d2 : (g'.1 : ℕ) < (g.1 : ℕ) + 1 := by exact_mod_cast c2
  have d3 : (g.2.1 : ℕ) < (g'.2.1 : ℕ) + 1 := by exact_mod_cast c3
  have d4 : (g'.2.1 : ℕ) < (g.2.1 : ℕ) + 1 := by exact_mod_cast c4
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- strictly above the parabola, if no vertex -/
theorem PP_strict {n : ℕ} (hn : 3 ≤ n) {p : ℝ × ℝ} (h : PP n p) (hv : ¬ ∃ t, t < n ∧ p = pt t) : p.1 ^ 2 < p.2 := by
  rcases PP_cases hn h with q | ⟨c, d, θ, hcd, t0, t1, rfl⟩ | hi
  · exact absurd q hv
  · obtain ⟨-, -, k3⟩ := adj_lt hn hcd
    have k : (0 : ℝ) < ((d : ℝ) - c) ^ 2 := by
      have : (d : ℝ) - c ≠ 0 := fun h => k3 (by exact_mod_cast (by linarith : (c : ℝ) = d))
      positivity
    have := mul_pos (mul_pos t0 (by linarith : 0 < 1 - θ)) k
    simp only [mx, pt]
    linarith
  · obtain ⟨B0, B1, -, -⟩ := PP_box hn h
    have key : ∀ k : ℕ, k + 1 < n → (k : ℝ) ≤ p.1 → p.1 ≤ k + 1 → p.1 ^ 2 < p.2 := by
      intro k hk h1 h2
      have := hi k (by omega)
      simp only [sv, hk, if_true] at this
      have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
      linarith
    rcases B1.eq_or_lt with k | k
    · refine key (n - 2) (by omega) ?_ ?_ <;> rw [Nat.cast_sub (by omega : 2 ≤ n)] <;> push_cast <;> linarith
    · have f0 := Nat.floor_le B0
      have f1 := Nat.lt_floor_add_one p.1
      refine key ⌊p.1⌋₊ ?_ f0 f1.le
      have : ((⌊p.1⌋₊ : ℕ) : ℝ) + 1 < n := by linarith
      exact_mod_cast this

theorem ell_T (w : Ell) (p q : ℝ × ℝ) : T p q w.vec = w.F p.1 q.1 + w.la * (p.2 - p.1 ^ 2) + w.mu * (q.2 - q.1 ^ 2) := by
  simp only [T, Ell.vec, Ell.F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- a gadget cap and a host cap that is no domino do not meet, and two host caps that are no dominoes do not meet, except at a cell -/
theorem big_alone {p q : ℝ × ℝ} (hp : PP (nn (17 * a + 1) ∅) p) (hq : PP (mm (14 * b + 1)) q) (hv : (¬ ∃ t, t < nn (17 * a + 1) ∅ ∧ p = pt t) ∨ ¬ ∃ t, t < mm (14 * b + 1) ∧ q = pt t)
    (d : {c : Ix0 // c.Ok (17 * a + 1) (14 * b + 1) (∅ : Finset ℝ).card}) (hd : ¬ Dom d.1) (h : T p q (cap0 (17 * a + 1) (14 * b + 1) ∅ d.1).vec = 0) :
    (∀ g : Gi a b, T p q (gad a b g).vec ≠ 0) ∧
    ∀ d' : {c : Ix0 // c.Ok (17 * a + 1) (14 * b + 1) (∅ : Finset ℝ).card}, ¬ Dom d'.1 → T p q (cap0 (17 * a + 1) (14 * b + 1) ∅ d'.1).vec = 0 → d = d' := by
  have n3 : 3 ≤ nn (17 * a + 1) ∅ := by rw [nA_eq]; omega
  have m3 : 3 ≤ mm (14 * b + 1) := by rw [mB_eq]; omega
  have neg : ∀ d' : {c : Ix0 // c.Ok (17 * a + 1) (14 * b + 1) (∅ : Finset ℝ).card}, T p q (cap0 (17 * a + 1) (14 * b + 1) ∅ d'.1).vec = 0 → (cap0 (17 * a + 1) (14 * b + 1) ∅ d'.1).F p.1 q.1 < 0 := by
    intro d' h'
    obtain ⟨c0, c1⟩ := cap_pos (gad_sys a b) (.inr d')
    have c0' : 0 < (cap0 (17 * a + 1) (14 * b + 1) ∅ d'.1).la := c0
    have c1' : 0 < (cap0 (17 * a + 1) (14 * b + 1) ∅ d'.1).mu := c1
    rw [ell_T] at h'
    rcases hv with hv | hv
    · have h1 := mul_pos c0' (sub_pos.2 (PP_strict n3 hp hv))
      have h2 := mul_nonneg c1'.le (sub_nonneg.2 (PP_par m3 hq))
      linarith
    · have h1 := mul_nonneg c0'.le (sub_nonneg.2 (PP_par n3 hp))
      have h2 := mul_pos c1' (sub_pos.2 (PP_strict m3 hq hv))
      linarith
  have B := big_box hd (neg d h)
  constructor
  · intro g hg
    obtain ⟨a1, a2, a3, a4⟩ := ell_box _ (in_ell g n3 m3 hp hq hg)
    have h1 : ((g.1 : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast g.1.isLt
    have h2 : ((g.2.1 : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast g.2.1.isLt
    have k1 : ⌊2 * p.1⌋ < 2 * ((17 * a + 1 : ℕ) : ℤ) := by rw [Int.floor_lt]; push_cast; linarith
    have k2 : ⌊2 * q.1⌋ < 2 * ((14 * b + 1 : ℕ) : ℤ) := by rw [Int.floor_lt]; push_cast; linarith
    have := ib_out B
    omega
  · intro d' hd' h'
    exact Subtype.ext (ib_sep B (big_box hd' (neg d' h')))

/-! ## 3. Two gadget caps on a grid edge -/

theorem det_zero {A B A' B' θ : ℝ} (t1 : θ < 1) (h : (1 - θ) * A + θ * B = 0) (h' : (1 - θ) * A' + θ * B' = 0) : A * B' = B * A' := by
  have : (1 - θ) * (A * B' - B * A') = 0 := by linear_combination B' * h - B * h'
  linarith [(mul_eq_zero.1 this).resolve_left (by linarith)]

theorem edge_row (i : Fin a) (j : Fin b) {κ κ' : Fin 6} (hκ : κ ≠ κ') {c d r : ℕ} (hcd : Adj (nn (17 * a + 1) ∅) c d) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < 1)
    (h : T (mx θ (pt c) (pt d)) (pt r) (gad a b (i, j, κ)).vec = 0) (h' : T (mx θ (pt c) (pt d)) (pt r) (gad a b (i, j, κ')).vec = 0) :
    ∃ m : Fin 7, c = pk (i, j, m) ∧ d = c + 1 ∧ r = pr (i, j, m) ∧ θ = (sn m : ℝ) / 20 := by
  have hi := i.isLt
  have hj := j.isLt
  rw [T_mx1, T_vec, T_vec] at h h'
  rcases hcd with ⟨rfl, -⟩ | ⟨rfl, hd⟩
  · have nz : ∀ κ₀, (1 - θ) * (gad a b (i, j, κ₀)).F c r + θ * (gad a b (i, j, κ₀)).F ((c + 1 : ℕ) : ℝ) r = 0 → (gad a b (i, j, κ₀)).F c r * (gad a b (i, j, κ₀)).F ((c + 1 : ℕ) : ℝ) r < 0 := by
      intro κ₀ h₀
      rcases mean_zero t0 t1 h₀ with ⟨A, B⟩ | q
      · exfalso
        obtain ⟨b1, b2, b3, b4⟩ := zero_box (i, j, κ₀) A.le
        simp only at b1 b2 b3 b4
        obtain ⟨u, hu⟩ : ∃ u : Fin 16, (c : ℤ) = 12 + 17 * (i : ℕ) + ((u : ℕ) - 10) := ⟨⟨c - (2 + 17 * (i : ℕ)), by omega⟩, by push_cast; omega⟩
        obtain ⟨v, hv⟩ : ∃ v : Fin 14, (r : ℤ) = 6 + 14 * (j : ℕ) + ((v : ℕ) - 5) := ⟨⟨r - (1 + 14 * (j : ℕ)), by omega⟩, by push_cast; omega⟩
        rw [gad_int (i, j, κ₀) _ _ hu hv] at A
        rw [gad_int (i, j, κ₀) ((u : ℕ) - 10 + 1) _ (by push_cast; rw [hu]; ring) hv] at B
        exact (tabZ κ₀ u v (by exact_mod_cast A)).1 (by exact_mod_cast B)
      · exact q
    have S := nz κ h
    obtain ⟨u, v, hu, hv⟩ : ∃ (u : Fin 17) (v : Fin 14), (c : ℤ) = 12 + 17 * (i : ℕ) + ((u : ℕ) - 11) ∧ (r : ℤ) = 6 + 14 * (j : ℕ) + ((v : ℕ) - 5) := by
      rcases mul_neg_iff.1 S with ⟨-, q⟩ | ⟨q, -⟩
      · obtain ⟨b1, b2, b3, b4⟩ := zero_box (i, j, κ) q.le
        simp only at b1 b2 b3 b4
        exact ⟨⟨c - (1 + 17 * (i : ℕ)), by omega⟩, ⟨r - (1 + 14 * (j : ℕ)), by omega⟩, by push_cast; omega, by push_cast; omega⟩
      · obtain ⟨b1, b2, b3, b4⟩ := zero_box (i, j, κ) q.le
        simp only at b1 b2 b3 b4
        exact ⟨⟨c - (1 + 17 * (i : ℕ)), by omega⟩, ⟨r - (1 + 14 * (j : ℕ)), by omega⟩, by push_cast; omega, by push_cast; omega⟩
    have F0 : ∀ κ₀, (gad a b (i, j, κ₀)).F c r = (Pz κ₀ ((u : ℕ) - 11) ((v : ℕ) - 5) : ℤ) := fun κ₀ => gad_int (i, j, κ₀) _ _ hu hv
    have F1 : ∀ κ₀, (gad a b (i, j, κ₀)).F ((c + 1 : ℕ) : ℝ) r = (Pz κ₀ ((u : ℕ) - 11 + 1) ((v : ℕ) - 5) : ℤ) := fun κ₀ => gad_int (i, j, κ₀) _ _ (by push_cast; rw [hu]; ring) hv
    have D := det_zero t1 h h'
    rw [F0, F1] at h S D
    rw [F0, F1] at D
    obtain ⟨m, m1, m2, m3⟩ := tabE κ κ' hκ u v (by exact_mod_cast S) (by exact_mod_cast D)
    refine ⟨m, ?_, rfl, ?_, ?_⟩
    · simp only [pk]; omega
    · simp only [pr]; omega
    · have t := (tabS m κ).2.2 m3
      rw [show ((sk m : ℕ) : ℤ) - 1 = ((sk m : ℕ) : ℤ) - 2 + 1 by ring, m1, m2] at t
      have t' : (20 - (sn m : ℝ)) * ((Pz κ ((u : ℕ) - 11) ((v : ℕ) - 5) : ℤ) : ℝ) + sn m * ((Pz κ ((u : ℕ) - 11 + 1) ((v : ℕ) - 5) : ℤ) : ℝ) = 0 := by exact_mod_cast t
      have ne : ((Pz κ ((u : ℕ) - 11 + 1) ((v : ℕ) - 5) : ℤ) : ℝ) - ((Pz κ ((u : ℕ) - 11) ((v : ℕ) - 5) : ℤ) : ℝ) ≠ 0 := by
        intro e
        rw [show ((Pz κ ((u : ℕ) - 11 + 1) ((v : ℕ) - 5) : ℤ) : ℝ) = ((Pz κ ((u : ℕ) - 11) ((v : ℕ) - 5) : ℤ) : ℝ) by linarith] at S
        exact absurd (mul_self_nonneg _) (not_le.2 S)
      have : (((Pz κ ((u : ℕ) - 11 + 1) ((v : ℕ) - 5) : ℤ) : ℝ) - ((Pz κ ((u : ℕ) - 11) ((v : ℕ) - 5) : ℤ) : ℝ)) * (θ - (sn m : ℝ) / 20) = 0 := by linear_combination h - t' / 20
      linarith [(mul_eq_zero.1 this).resolve_left ne]
  · exfalso
    have hi' : ((i : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast hi
    have p0 : 0 < (gad a b (i, j, κ)).F ((0 : ℕ) : ℝ) r := by
      rw [gad_F]; apply out_box; left; simp only; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
    have p1 : 0 < (gad a b (i, j, κ)).F d r := by
      rw [gad_F]; apply out_box; right; left
      have : (d : ℝ) = 17 * a + 101 := by rw [nA_eq] at hd; exact_mod_cast (by omega : d = 17 * a + 101)
      simp only; rw [this]; linarith
    have := mul_pos (by linarith : 0 < 1 - θ) p0
    have := mul_pos t0 p1
    linarith

theorem edge_col (i : Fin a) (j : Fin b) {κ κ' : Fin 6} (hκ : κ ≠ κ') {c d t : ℕ} (hcd : Adj (mm (14 * b + 1)) c d) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < 1)
    (h : T (pt t) (mx θ (pt c) (pt d)) (gad a b (i, j, κ)).vec = 0) (h' : T (pt t) (mx θ (pt c) (pt d)) (gad a b (i, j, κ')).vec = 0) : False := by
  have hi := i.isLt
  have hj := j.isLt
  rw [T_mx2, T_vec, T_vec] at h h'
  rcases hcd with ⟨rfl, -⟩ | ⟨rfl, hd⟩
  · have nz : ∀ κ₀, (1 - θ) * (gad a b (i, j, κ₀)).F t c + θ * (gad a b (i, j, κ₀)).F t ((c + 1 : ℕ) : ℝ) = 0 → (gad a b (i, j, κ₀)).F t c * (gad a b (i, j, κ₀)).F t ((c + 1 : ℕ) : ℝ) < 0 := by
      intro κ₀ h₀
      rcases mean_zero t0 t1 h₀ with ⟨A, B⟩ | q
      · exfalso
        obtain ⟨b1, b2, b3, b4⟩ := zero_box (i, j, κ₀) A.le
        simp only at b1 b2 b3 b4
        obtain ⟨u, hu⟩ : ∃ u : Fin 16, (t : ℤ) = 12 + 17 * (i : ℕ) + ((u : ℕ) - 10) := ⟨⟨t - (2 + 17 * (i : ℕ)), by omega⟩, by push_cast; omega⟩
        obtain ⟨v, hv⟩ : ∃ v : Fin 14, (c : ℤ) = 6 + 14 * (j : ℕ) + ((v : ℕ) - 5) := ⟨⟨c - (1 + 14 * (j : ℕ)), by omega⟩, by push_cast; omega⟩
        rw [gad_int (i, j, κ₀) _ _ hu hv] at A
        rw [gad_int (i, j, κ₀) _ ((v : ℕ) - 5 + 1) hu (by push_cast; rw [hv]; ring)] at B
        exact (tabZ κ₀ u v (by exact_mod_cast A)).2 (by exact_mod_cast B)
      · exact q
    have S := nz κ h
    have S' := nz κ' h'
    obtain ⟨u, v, hu, hv⟩ : ∃ (u : Fin 16) (v : Fin 15), (t : ℤ) = 12 + 17 * (i : ℕ) + ((u : ℕ) - 10) ∧ (c : ℤ) = 6 + 14 * (j : ℕ) + ((v : ℕ) - 6) := by
      rcases mul_neg_iff.1 S with ⟨-, q⟩ | ⟨q, -⟩
      · obtain ⟨b1, b2, b3, b4⟩ := zero_box (i, j, κ) q.le
        simp only at b1 b2 b3 b4
        exact ⟨⟨t - (2 + 17 * (i : ℕ)), by omega⟩, ⟨c - 14 * (j : ℕ), by omega⟩, by push_cast; omega, by push_cast; omega⟩
      · obtain ⟨b1, b2, b3, b4⟩ := zero_box (i, j, κ) q.le
        simp only at b1 b2 b3 b4
        exact ⟨⟨t - (2 + 17 * (i : ℕ)), by omega⟩, ⟨c - 14 * (j : ℕ), by omega⟩, by push_cast; omega, by push_cast; omega⟩
    have F0 : ∀ κ₀, (gad a b (i, j, κ₀)).F t c = (Pz κ₀ ((u : ℕ) - 10) ((v : ℕ) - 6) : ℤ) := fun κ₀ => gad_int (i, j, κ₀) _ _ hu hv
    have F1 : ∀ κ₀, (gad a b (i, j, κ₀)).F t ((c + 1 : ℕ) : ℝ) = (Pz κ₀ ((u : ℕ) - 10) ((v : ℕ) - 6 + 1) : ℤ) := fun κ₀ => gad_int (i, j, κ₀) _ _ hu (by push_cast; rw [hv]; ring)
    have D := det_zero t1 h h'
    rw [F0, F1] at S S' D
    rw [F0, F1] at D
    exact tabF κ κ' hκ u v (by exact_mod_cast S) (by exact_mod_cast S') (by exact_mod_cast D)
  · have hj' : ((j : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast hj
    have p0 : 0 < (gad a b (i, j, κ)).F t ((0 : ℕ) : ℝ) := by
      rw [gad_F]; apply out_box; right; right; left; simp only; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
    have p1 : 0 < (gad a b (i, j, κ)).F t d := by
      rw [gad_F]; apply out_box; right; right; right
      have : (d : ℝ) = 14 * b + 101 := by rw [mB_eq] at hd; exact_mod_cast (by omega : d = 14 * b + 101)
      simp only; rw [this]; linarith
    have := mul_pos (by linarith : 0 < 1 - θ) p0
    have := mul_pos t0 p1
    linarith

/-! ## 4. The classification -/

/-- a cell does not contain all vertices -/
theorem inc_ne_univ {ι : Type} {N1 M1 : ℕ} {C : ι → Ell} (t : ZMod (nn N1 ∅)) (r : ZMod (mm M1)) : {v | Inc N1 M1 ∅ C t r v} ≠ Set.univ := by
  intro h
  have h1 : (Sum.inl (t + 1) : Vtx ι N1 M1 ∅) ∈ {v | Inc N1 M1 ∅ C t r v} := by rw [h]; trivial
  have h2 : t = t + 1 ∨ t = t + 1 + 1 := h1
  have n1 : 2 < nn N1 ∅ := by simp only [nn]; omega
  have l := ZMod.val_lt t
  have v1 := val_add_one (by omega : 1 < nn N1 ∅) t
  have v2 := val_add_one (by omega : 1 < nn N1 ∅) (t + 1)
  rcases h2 with h | h
  · have := congrArg ZMod.val h
    rw [v1] at this; split_ifs at this <;> omega
  · have := congrArg ZMod.val h
    rw [v2, v1] at this; split_ifs at this <;> omega

/-- a maximal proper face is a valid cell, or a special point of a copy, or has at most four vertices -/
theorem classify {Z : Set (Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅)} (hZ : PU6.IsFace (acn a b) Z) (hne : Z ≠ Set.univ)
    (hmax : ∀ Z', PU6.IsFace (acn a b) Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ) :
    (∃ t r, ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r ∧ Z = {v | Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r v}) ∨
    (∃ s : Gs a b, Z = {v | SI pk pr p1 p2 s v}) ∨ Z.ncard ≤ 4 := by
  have hA := gad_sys a b
  have n3 : 3 ≤ nn (17 * a + 1) ∅ := by rw [nA_eq]; omega
  have m3 : 3 ≤ mm (14 * b + 1) := by rw [mB_eq]; omega
  obtain ⟨p, q, hp, hq, hx⟩ := point_of hA hZ hne
  by_cases hd : ∃ d : {c : Ix0 // c.Ok (17 * a + 1) (14 * b + 1) (∅ : Finset ℝ).card}, Dom d.1 ∧ (Sum.inr (Sum.inr (Sum.inr d)) : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ∈ Z
  · left
    obtain ⟨d, hD, hd⟩ := hd
    obtain ⟨t, r, o, hs⟩ := host_facet hA hp hq hx d hD hd
    exact ⟨t, r, o, ((hmax _ (face_cell hA o) hs).resolve_right (inc_ne_univ t r)).symm⟩
  by_cases hv : (∃ t, t < nn (17 * a + 1) ∅ ∧ p = pt t) ∧ ∃ t, t < mm (14 * b + 1) ∧ q = pt t
  · left
    obtain ⟨⟨t, ht, rfl⟩, r, hr, rfl⟩ := hv
    have vt : ((t : ℕ) : ZMod (nn (17 * a + 1) ∅)).val = t := ZMod.val_natCast_of_lt ht
    have vr : ((r : ℕ) : ZMod (mm (14 * b + 1))).val = r := ZMod.val_natCast_of_lt hr
    have e1 : ∀ e, TT (17 * a + 1) (14 * b + 1) ∅ (t : ZMod (nn (17 * a + 1) ∅)) (r : ZMod (mm (14 * b + 1))) e = T (pt t) (pt r) e := by
      intro e; unfold TT; rw [vt, vr, col0 ht]
    have o : ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) (t : ZMod (nn (17 * a + 1) ∅)) (r : ZMod (mm (14 * b + 1))) := by
      intro c
      have h := (hx (.inr (.inr c))).1
      have e2 : T (pt t) (pt r) (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inr (.inr c))) = (cap (17 * a + 1) (14 * b + 1) ∅ (gad a b) c).F t r := T_vec _ _ _
      rw [e2] at h
      unfold PT4.Arith.val
      rw [vt, vr, col0 ht]; exact h
    refine ⟨_, _, o, ?_⟩
    ext v
    show v ∈ Z ↔ Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) _ _ v
    rw [← (form_val hA o v).2, ← (hx v).2, e1]
  right
  have hv' := not_and_or.1 hv
  have NC := ncard_split Z
  have SA : {i | (Sum.inl i : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ∈ Z} = {i | sv (nn (17 * a + 1) ∅) i.val p = 0} := by
    ext i
    show (Sum.inl i : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ∈ Z ↔ sv (nn (17 * a + 1) ∅) i.val p = 0
    rw [← (hx _).2, T_inl]
  have SB : {j | (Sum.inr (Sum.inl j) : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ∈ Z} = {j | sv (mm (14 * b + 1)) j.val q = 0} := by
    ext i
    show (Sum.inr (Sum.inl i) : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ∈ Z ↔ sv (mm (14 * b + 1)) i.val q = 0
    rw [← (hx _).2, T_inr]
  rw [SA, SB] at NC
  have A2 := sides_le2 n3 hp
  have B2 := sides_le2 m3 hq
  have pair : ∀ c c' : Kap (Gi a b) (17 * a + 1) (14 * b + 1) ∅, (Sum.inr (Sum.inr c) : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ∈ Z → (Sum.inr (Sum.inr c') : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ∈ Z →
      c ≠ c' → ∃ i j κ κ', c = .inl (i, j, κ) ∧ c' = .inl (i, j, κ') ∧ κ ≠ κ' := by
    intro c c' h h' hc
    have z := (hx _).2.2 h
    have z' := (hx _).2.2 h'
    rcases c with g | d <;> rcases c' with g' | d'
    · obtain ⟨s1, s2⟩ := same_copy g g' (in_ell g n3 m3 hp hq z) (in_ell g' n3 m3 hp hq z')
      obtain ⟨i, j, κ⟩ := g
      obtain ⟨i', j', κ'⟩ := g'
      simp only at s1 s2
      subst s1 s2
      exact ⟨i, j, κ, κ', rfl, rfl, fun h => hc (by rw [h])⟩
    · exact absurd z ((big_alone hp hq hv' d' (fun k => hd ⟨d', k, h'⟩) z').1 g)
    · exact absurd z' ((big_alone hp hq hv' d (fun k => hd ⟨d, k, h⟩) z).1 g')
    · exact absurd (congrArg Sum.inr ((big_alone hp hq hv' d (fun k => hd ⟨d, k, h⟩) z).2 d' (fun k => hd ⟨d', k, h'⟩) z')) hc
  have C2 : {c | (Sum.inr (Sum.inr c) : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ∈ Z}.ncard ≤ 2 := by
    by_contra hc
    rw [not_le, Set.two_lt_ncard_iff] at hc
    obtain ⟨c1, c2, c3, h1, h2, h3, h12, h13, h23⟩ := hc
    obtain ⟨i, j, κ1, κ2, rfl, rfl, k12⟩ := pair c1 c2 h1 h2 h12
    obtain ⟨i', j', κ1', κ3, e1, rfl, k13⟩ := pair _ c3 h1 h3 h13
    simp only [Sum.inl.injEq, Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl, rfl⟩ := e1
    have k23 : κ2 ≠ κ3 := fun h => h23 (by rw [h])
    exact no3 k12 k13 k23 (in_ell (i, j, κ1) n3 m3 hp hq ((hx _).2.2 h1)) (in_ell (i, j, κ2) n3 m3 hp hq ((hx _).2.2 h2)) (in_ell (i, j, κ3) n3 m3 hp hq ((hx _).2.2 h3))
  by_cases C1 : {c | (Sum.inr (Sum.inr c) : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ∈ Z}.ncard ≤ 1
  · right
    rw [NC]
    rcases hv' with h | h
    · have : {i : ZMod (nn (17 * a + 1) ∅) | sv (nn (17 * a + 1) ∅) i.val p = 0}.ncard ≤ 1 := by
        rcases PP_cases n3 hp with k | ⟨c, d, θ, hcd, t0, t1, rfl⟩ | k
        · exact absurd k h
        · exact sides_le1 n3 hcd t0 t1
        · rw [sides_0 k]; norm_num
      omega
    · have : {i : ZMod (mm (14 * b + 1)) | sv (mm (14 * b + 1)) i.val q = 0}.ncard ≤ 1 := by
        rcases PP_cases m3 hq with k | ⟨c, d, θ, hcd, t0, t1, rfl⟩ | k
        · exact absurd k h
        · exact sides_le1 m3 hcd t0 t1
        · rw [sides_0 k]; norm_num
      omega
  · rw [not_le, Set.one_lt_ncard_iff] at C1
    obtain ⟨c, c', h1, h2, hc⟩ := C1
    obtain ⟨i, j, κ, κ', rfl, rfl, k⟩ := pair c c' h1 h2 hc
    have z := (hx _).2.2 h1
    have z' := (hx _).2.2 h2
    rcases PP_cases n3 hp with ⟨t, ht, e1⟩ | ⟨c, d, θ, hcd, t0, t1, e1⟩ | k1
    · rcases PP_cases m3 hq with ⟨r, hr, e2⟩ | ⟨c, d, θ, hcd, t0, t1, e2⟩ | k2
      · exact absurd ⟨⟨t, ht, e1⟩, r, hr, e2⟩ hv
      · exfalso
        rw [e1, e2] at z z'
        exact edge_col i j k hcd t0 t1 z z'
      · right; rw [NC, sides_0 k2]; omega
    · rcases PP_cases m3 hq with ⟨r, hr, e2⟩ | ⟨c', d', θ', hcd', t0', t1', e2⟩ | k2
      · left
        rw [e1, e2] at z z'
        obtain ⟨m, m1, m2, m3', m4⟩ := edge_row i j k hcd t0 t1 z z'
        refine ⟨(i, j, m), ?_⟩
        have ep : p = spt (px (i, j, m)) (pk (i, j, m)) := by
          rw [e1, m2, pk_px, m4, m1]
          refine Prod.ext ?_ ?_ <;> simp only [mx, pt, spt] <;> push_cast <;> ring
        ext v
        show v ∈ Z ↔ SI pk pr p1 p2 (i, j, m) v
        rw [← (spec_val (gad_spc a b) (i, j, m) v).2, ← (hx v).2, ep, e2, m3']
      · right
        have u1 := sides_le1 n3 hcd t0 t1
        have u2 := sides_le1 m3 hcd' t0' t1'
        rw [← e1] at u1
        rw [← e2] at u2
        rw [NC]; omega
      · right; rw [NC, sides_0 k2]; omega
    · right; rw [NC, sides_0 k1]; omega

end

end PT4.Acn

#print axioms PT4.Acn.classify
