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

Objects. m and n are natural numbers, and k = m + 1 is the number of planes. A vector of R^(2k+1) is y = ((y_0, ..., y_m), h) with y_i in R^2 and the height h. For a residue t modulo n put d_t(z) = cos(ang t) z_0 + sin(ang t) z_1, with ang t = 2 pi t/n. A cell is a tuple t = (t_0, ..., t_m) of residues, and its form is TT_t(y) = h - sum_i d_(t_i)(y_i). For l = 1, ..., m the map emb_l : R^5 -> R^(2k+1) puts the two planes of R^5 at the places 0 and l. Then TT_t(emb_l x) = T_(t_0, t_l)(x), where T is the form of a cell in dimension 4 (TT_emb).
The forced vectors bs are the vertices of the k regular polygons and the images under the maps emb_l of the forced caps of dimension 4 (eight families, one cap in each row). Each forced vector is emb_l of a forced vector b of dimension 4 for some l, because m >= 1 (pr_surj, bs_pr).
A cell (t, r) of dimension 4 is a boundary cell (FB) if it is in the rim of a forced cap; it then lies in no hole of a forced cap (fb_fv). A cell t is a B-cell (BC) if all pairs (t_0, t_l) are boundary cells. FVd(t) says that no pair (t_0, t_l) is in a hole of a forced cap. Fr(t) says that all classes t_0 - 3 t_l are in 52, ..., n - 5.
General caps are vectors w_k. Vl(t) says that FVd(t) holds and that all TT_t(w_k) >= 0. They are admissible (AdmE) if each w_k has a positive height; TT_t(w_k) < 0 for some t; no cell is negative on two of them; TT_t(w_k) < 0 only for cells with Fr(t); and the forms TT_t with Vl(t) and TT_t(w_k) = 0 have only the multiples of w_k as common zeros. gd lists the forced vectors and the general caps.

1. Small facts. one_ne, two_ne: for n >= 55 the numbers 1 and 2 are not 0 modulo n (small_ne). crs_diff: if we change the residue at one place j from c to c + u, the form changes by d_c(y_j) - d_(c+u)(y_j). ex_BC: if s = (s_1, s_2) is a boundary cell, there is a B-cell t with t_0 = s_1 and t_l = s_2: at all other places take a residue c such that (s_1, c) is a boundary cell (col_three; here 3 must be invertible modulo n). ex_cell: each forced vector b of dimension 4 has a boundary cell in its table: for a polygon vertex use a boundary cell in its column or row (gcol3, grow3), for a cap use a cell of its rim.
2. cross. Let y be a vector such that TT_t(y) = 0 for each B-cell t whose pair (t_0, t_l) is in the table of b. Let j != l be another place. Take a boundary cell (t, r) in the table of b and a residue c such that (t, c), (t, c+1), (t, c-1) are boundary cells. The B-cell with t_0 = t, t_l = r and c at the other places, and the two B-cells with c + 1 or c - 1 at the place j, all give the value 0. So by crs_diff d_c(y_j) = d_(c+1)(y_j) = d_(c-1)(y_j). The three directions are different points of a circle, so they are not on a line, and y_j = 0 (circle3). So y = emb_l(x) for a vector x of R^5 (emb_of_zero). For each boundary cell s in the table of b, ex_BC gives T_s(x) = 0. By the kernel lemma of dimension 4 (bkernel), x is a multiple of the vector of b. So y is a multiple of the forced vector emb_l(b).
3. sep. If TT_t(y) = 0 for all B-cells t, then by cross y = emb_l(x), where x is a multiple of a polygon vertex, and T_s(x) = 0 for all boundary cells s. By gforms_sep x = 0. So y = 0.
4. Labels. neg_hole: a forced cap is negative only at the cells of its hole (cap_sign). fr_fv: the classes of the cells in the holes are in 0, ..., 48, and a cell with Fr has classes in 52, ..., n - 5. These are different modulo n. So Fr(t) implies FVd(t). cap_label: suppose that a forced vector b is a positive multiple of the cap q at the pair l. The cap q is negative at its centre, so b is negative at each cell t with (t_0, t_l) equal to this centre. A polygon vertex is nonnegative at all cells, so b is a cap. If its place is l, the centre of q is in both holes, and two different forced caps have disjoint holes (fh_inj), so b = q. If its place is l' != l, choose t_(l') such that (t_0, t_(l')) is a boundary cell. Then b is not negative at t, a contradiction.
bs_label: two forced vectors, one a positive multiple of the other, have the same label. If one is a cap, use cap_label. For two polygon vertices (i, j) and (i', j') the form gives A(t_i - j), where A(u) >= 0 and A(u) = 0 only for u = 0, 1 (A_sign). If i = i', the zero sets {j, j+1} and {j', j'+1} are equal, so j = j', because 2 != 0. If i != i', choose t_i = j and t_(i') = j' + 3. Then one value is 0 and the other is A(3) != 0, a contradiction.
5. bs_height: a forced vector is emb_l(b), its height is the last coordinate of b, and this is positive in dimension 4 (g4_height). g4_span: the forced vectors of dimension 4 span R^5. bs_span: so the span of the forced vectors contains all images emb_l(R^5). Each vector is a sum of vectors with one nonzero place, or with only the height, and each of these is in the image of some emb_l.
6. expo. Let F_s be finitely many linear forms, x_a vectors, and V a set of indices s with F_s(x_a) >= 0 for all s in V and all a. Suppose that b = a whenever each F_s with s in V and F_s(x_a) = 0 also has F_s(x_b) = 0. Then H = the sum of the F_s with s in V and F_s(x_a) = 0 satisfies H(x_a) = 0 and H(x_b) > 0 for b != a: a sum of nonnegative numbers is 0 only if all are 0.
7. kernel_even. Let y be a zero of all TT_t with Vl(t) and TT_t(x) = 0, where x is a listed vector. If x is a forced vector emb_l(b), each B-cell t satisfies Vl(t) (BC.vl), and TT_t(x) = 0 exactly if (t_0, t_l) is in the table of b (bs_pr_zero). So cross gives the claim. If x is a general cap, the claim is the last condition of AdmE.
8. label_even: two listed vectors on one ray have the same label. For two forced vectors use bs_label. A general cap is negative at some cell t. Then Fr(t), so FVd(t), and all forced vectors are nonnegative at t (bs_nonneg). So a vector that is negative at t is a general cap, and it is the same one, because no cell is negative on two general caps.
9. hpoly_even. The listed vectors span the space (bs_span), and all heights are positive. Each vector is exposed: by expo it is enough to show that x_b is x_a if each TT_t with Vl(t) that is 0 at x_a is 0 at x_b. By kernel_even x_b = c x_a, the heights give c > 0, and label_even gives b = a.

=== STATEMENTS
* one_ne : For every natural number n >= 55: 1 != 0 in Z/n.
  Reader verdict: FAITHFUL
* two_ne : For every natural number n >= 55: 2 != 0 in Z/n.
  Reader verdict: FAITHFUL
* ex_BC : Let 3 be a unit in Z/n, l in {1, ..., m} and s = (s_1, s_2) a boundary cell of dimension 4 (a cell in the rim of a forced cap). Then there is a cell t = (t_0, ..., t_m) such that every pair (t_0, t_j), j = 1, ..., m, is a boundary cell, t_0 = s_1 and t_l = s_2. There is no lower bound for n.
  Reader verdict: FAITHFUL
* ex_cell : Let n >= 55 and 3 a unit in Z/n. For each forced vector b of dimension 4 (a vertex of one of the two polygons or a forced cap) there is a boundary cell s that is in the table of b. For the vertex i of the first polygon this means s_1 = i or s_1 = i + 1, for the vertex j of the second polygon s_2 = j or s_2 = j + 1, and for a cap that s is in its rim.
  Reader verdict: FAITHFUL
* cross : Let n >= 55 and 3 a unit in Z/n, l in {1, ..., m}, b a forced vector of dimension 4 and y in R^(2(m+1)) x R. If TT_t(y) = 0 for every B-cell t whose pair (t_0, t_l) is in the table of b, then y is a real multiple of the forced vector with the label (l, b). For a vertex of the first polygon this is the vertex of the polygon 0, for a vertex of the second polygon the vertex of the polygon l, and for a cap the image of the cap in the planes 0 and l.
  Reader verdict: FAITHFUL
* sep : Let n >= 55, 3 a unit in Z/n and m >= 1. If TT_t(y) = 0 for every B-cell t, then y = 0.
  Reader verdict: FAITHFUL
* fr_fv : Let n be a nonzero natural number and t a cell such that for every l in {1, ..., m} there is a natural number c with 52 <= c, c + 5 <= n and t_0 - 3 t_l = c in Z/n. Then for every l the pair (t_0, t_l) is in no hole of a forced cap.
  Reader verdict: FAITHFUL
* bs_label : Let n >= 55 and 3 a unit in Z/n. If a and b are labels of forced vectors in R^(2(m+1)) x R and the vector of b is c times the vector of a with c > 0, then b = a.
  Reader verdict: FAITHFUL
* bs_height : Let n >= 7 and m >= 1. Every forced vector has a positive last coordinate (height).
  Reader verdict: FAITHFUL
* bs_span : Let n >= 55 and m >= 1. The forced vectors span the real vector space R^(2(m+1)) x R.
  Reader verdict: FAITHFUL
* expo : Let E be a real vector space, S a finite index type, F_s (s in S) linear forms on E, x_a (a in I, any index type) vectors of E and V a condition on S. Assume that F_s(x_a) >= 0 for all s with V(s) and all a, and that for all a, b: if every s with V(s) and F_s(x_a) = 0 has F_s(x_b) = 0, then b = a. Then for every a there is a linear form H on E with H(x_a) = 0 and H(x_b) > 0 for all b != a.
  Reader verdict: FAITHFUL
* kernel_even : Let n >= 55, 3 a unit in Z/n, m >= 1 and w an admissible family of general caps in R^(2(m+1)) x R (condition AdmE: positive heights; each w_k is negative at some cell; no cell is negative at two of them; each cell that is negative at some w_k has all classes t_0 - 3 t_l in 52, ..., n-5; the forms of the valid cells that vanish at w_k have only the multiples of w_k as common zeros). Let x be a listed vector (a forced vector or some w_k) and y a vector with TT_t(y) = 0 for every valid cell t with TT_t(x) = 0. Then y = r x for some real r. A cell is valid if no pair (t_0, t_l) is in a hole of a forced cap and TT_t(w_k) >= 0 for all k. For the general caps the claim is one of the hypotheses.
  Reader verdict: FAITHFUL
* hpoly_even : Let n >= 55, 3 a unit in Z/n, m >= 1 and w an admissible family of general caps in R^(2(m+1)) x R, with any index set. Then the family of all listed vectors (forced vectors and the w_k) satisfies HPoly: it spans the space, some linear form is positive on all of them, and for each listed vector there is a linear form that is 0 at it and positive at all other listed vectors.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap PT4.Cap.Comb PT4.Cap.Ker

namespace Krn

/-! ## 1. Crosses -/

section
variable {m n : ℕ}

theorem one_ne (hn : 55 ≤ n) : (1 : ZMod n) ≠ 0 := fun e => small_ne hn 0 1 (by norm_num) (by norm_num) (by push_cast; exact e.symm)
theorem two_ne (hn : 55 ≤ n) : (2 : ZMod n) ≠ 0 := fun e => small_ne hn 0 2 (by norm_num) (by norm_num) (by push_cast; exact e.symm)

/-- the change of the form when one place of the cross is moved by u -/
theorem crs_diff (l : Fin m) (t r c u : ZMod n) {j : Fin m} (hj : j ≠ l) (y : Sp (m + 1)) :
    TT (crs l t r c (Pi.single j u)) y = TT (crs l t r c 0) y + dt c (y.1 j.succ) - dt (c + u) (y.1 j.succ) := by
  have h : ∑ i, (dt (crs l t r c (Pi.single j u) i) (y.1 i) - dt (crs l t r c 0 i) (y.1 i)) = dt (c + u) (y.1 j.succ) - dt c (y.1 j.succ) := by
    rw [Finset.sum_eq_single j.succ]
    · rw [crs_ne l t r c _ hj, crs_ne l t r c _ hj, Pi.single_eq_same, Pi.zero_apply, add_zero]
    · intro i _ hi
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rw [crs_zero, crs_zero, sub_self]
      · by_cases hl : i = l
        · subst hl; rw [crs_same, crs_same, sub_self]
        · have hij : i ≠ j := fun e => hi (by rw [e])
          rw [crs_ne l t r c _ hl, crs_ne l t r c _ hl, Pi.single_eq_of_ne hij, Pi.zero_apply, sub_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_sub_distrib] at h
  rw [TT_apply, TT_apply]
  linarith

/-- each boundary cell of a pair is the pair cell of a B-cell -/
theorem ex_BC (h3 : IsUnit (3 : ZMod n)) (l : Fin m) (s : Cl n) (h : FB s) : ∃ t : Ce (m + 1) n, BC t ∧ t 0 = s.1 ∧ t l.succ = s.2 := by
  obtain ⟨c, hc⟩ := col_three h3 s.1
  exact ⟨crs l s.1 s.2 c 0, crs_BC h hc (fun _ => .inl rfl), crs_zero _ _ _ _ _, crs_same _ _ _ _ _⟩

/-- the vector has only the places 0 and l.succ -/
theorem emb_of_zero (l : Fin m) (y : Sp (m + 1)) (h : ∀ j : Fin m, j ≠ l → y.1 j.succ = 0) :
    y = emb l ![y.1 0 0, y.1 0 1, y.1 l.succ 0, y.1 l.succ 1, y.2] := by
  refine Prod.ext (funext fun i => ?_) rfl
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · rw [emb_zero]; funext e; fin_cases e <;> rfl
  · by_cases hl : i = l
    · subst hl; rw [emb_succ]; funext e; fin_cases e <;> rfl
    · rw [emb_ne l _ (Fin.succ_ne_zero i) (fun e => hl (Fin.succ_injective _ e))]; exact h i hl

end

section
variable {m n : ℕ} [NeZero n]

omit [NeZero n] in
/-- each forced vector of dimension 4 lies on a boundary cell -/
theorem ex_cell (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (b : V4 n) : ∃ s : Cl n, FB s ∧ I4 s b := by
  rcases b with (i | j) | a
  · obtain ⟨r, _, _, _, _, _, v, _, _⟩ := Pair.gcol3 hn h3 i
    exact ⟨(i, r), v, .inl rfl⟩
  · obtain ⟨t, _, _, _, _, _, v, _, _⟩ := Pair.grow3 hn j
    exact ⟨(t, j), v, .inl rfl⟩
  · have h : ∃ e, e ∈ (fam a.1).1.bd := by cases (fam a.1).1 <;> exact ⟨_, List.mem_cons_self⟩
    obtain ⟨e, he⟩ := h
    exact ⟨shift (fce a) e, ⟨a, e, he, rfl⟩, ⟨e, he, rfl⟩⟩

/-- **(2.2) for a forced vector, from the B-cells only.** -/
theorem cross (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (l : Fin m) (b : V4 n) (y : Sp (m + 1))
    (h : ∀ t : Ce (m + 1) n, BC t → I4 (t 0, t l.succ) b → TT t y = 0) : ∃ r : ℝ, y = r • bs (pr l b) := by
  have hz : ∀ j : Fin m, j ≠ l → y.1 j.succ = 0 := by
    intro j hj
    obtain ⟨⟨t, r⟩, hf, hi⟩ := ex_cell hn h3 b
    obtain ⟨c, hc⟩ := col_three h3 t
    have f : ∀ e : Fin m → ZMod n, (∀ j, e j = 0 ∨ e j = 1 ∨ e j = -1) → TT (crs l t r c e) y = 0 := fun e he =>
      h _ (crs_BC hf hc he) (by rw [crs_zero, crs_same]; exact hi)
    have fs : ∀ u : ZMod n, (u = 1 ∨ u = -1) → dt (c + u) (y.1 j.succ) = dt c (y.1 j.succ) := by
      intro u hu
      have h0 := f 0 (fun _ => .inl rfl)
      have h1 := f (Pi.single j u) (fun i => by
        by_cases hij : i = j
        · subst hij; rw [Pi.single_eq_same]; exact .inr hu
        · rw [Pi.single_eq_of_ne hij]; exact .inl rfl)
      rw [crs_diff l t r c u hj, h0] at h1
      linarith
    have g1 := fs 1 (.inl rfl)
    have g2 := fs (-1) (.inr rfl)
    have o1 := one_ne hn
    have o2 := two_ne hn
    obtain ⟨z0, z1⟩ := circle3 c (c + 1) (c + -1) (fun e => o1 (by linear_combination -e)) (fun e => o1 (by linear_combination e)) (fun e => o2 (by linear_combination e))
      0 (y.1 j.succ 0) (y.1 j.succ 1) (dt c (y.1 j.succ)) (by rw [add_zero, dt_apply]; ring) (by rw [add_zero, ← g1, dt_apply]; ring) (by rw [add_zero, ← g2, dt_apply]; ring)
    funext e; fin_cases e
    · exact z0
    · exact z1
  have hy := emb_of_zero l y hz
  obtain ⟨r, hr⟩ := Pair.bkernel hn h3 b ![y.1 0 0, y.1 0 1, y.1 l.succ 0, y.1 l.succ 1, y.2] (fun s hs hi => by
    obtain ⟨t, ht, t0, t1⟩ := ex_BC (m := m) h3 l s hs
    have e : (t 0, t l.succ) = s := by rw [t0, t1]
    have := h t ht (by rw [e]; exact hi)
    rw [hy, TT_emb, e] at this
    exact this)
  exact ⟨r, by rw [hy, hr, map_smul, bs_pr]⟩

/-- the forms of the B-cells separate the points -/
theorem sep (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) (y : Sp (m + 1)) (h : ∀ t : Ce (m + 1) n, BC t → TT t y = 0) : y = 0 := by
  obtain ⟨r, hr⟩ := cross hn h3 ⟨0, hm⟩ (.inl (.inl 0)) y (fun t ht _ => h t ht)
  rw [bs_pr, ← map_smul] at hr
  rw [hr, Pair.gforms_sep hn h3 (r • g4 n (.inl (.inl 0))) (fun s hs => by
    obtain ⟨t, ht, t0, t1⟩ := ex_BC (m := m) h3 ⟨0, hm⟩ s hs
    have := h t ht
    rwa [hr, TT_emb, t0, t1] at this), map_zero]

/-! ## 2. Labels -/

/-- a forced cap is negative only on its hole -/
theorem neg_hole (hn : 7 ≤ n) (q : Fin 8 × ZMod n) (s : Cl n) (h : T s (cap (fam q.1).1 (fce q)) < 0) : InHole (fam q.1).1 (fce q) s := by
  obtain ⟨_, k2, k3⟩ := cap_sign hn (fam q.1).1 (fce q) s
  by_contra k
  by_cases k' : InBd (fam q.1).1 (fce q) s
  · linarith [k2 k']
  · linarith [k3 k k']

omit [NeZero n] in
/-- a cell of the free region is in no hole of a pair cap -/
theorem fr_fv {t : Ce (m + 1) n} (h : Fr t) : FVd t := by
  rintro l ⟨i, j⟩ ⟨e, he, hs⟩
  obtain ⟨c, h1, h2, hc⟩ := h l
  have h1' : (52 : ℤ) ≤ c := by exact_mod_cast h1
  have h2' : (c : ℤ) + 5 ≤ n := by exact_mod_cast h2
  have hc' : cls (t 0, t l.succ) = (((c : ℕ) : ℤ) : ZMod n) := by rw [cls, hc]; simp
  rw [hs, Gen.cls_fce] at hc'
  have r := rng_hole i e he
  have := eq_of_cast hc' (by linarith) (by linarith)
  linarith

/-- a positive multiple of a pair cap is a forced vector only for the same label -/
theorem cap_label (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (l : Fin m) (q : Fin 8 × ZMod n) (b : Bs m n) (c : ℝ) (hc : 0 < c)
    (h : (bs b : Sp (m + 1)) = c • bs (.inr (l, q))) : b = .inr (l, q) := by
  have hn7 : 7 ≤ n := by omega
  have hq : T (fce q) (cap (fam q.1).1 (fce q)) < 0 := (cap_sign hn7 (fam q.1).1 (fce q) (fce q)).1 (centre_hole _ _)
  have hT : ∀ t : Ce (m + 1) n, t 0 = (fce q).1 → t l.succ = (fce q).2 → TT t (bs b) < 0 := by
    intro t t0 t1
    rw [h, map_smul, smul_eq_mul]
    refine mul_neg_of_pos_of_neg hc ?_
    show TT t (emb l (cap (fam q.1).1 (fce q))) < 0
    rw [TT_emb, t0, t1]; exact hq
  obtain ⟨r, _, _, _, _, _, v, _, _⟩ := Pair.gcol3 hn h3 (fce q).1
  rcases b with ⟨i, j⟩ | ⟨l', q'⟩
  · have := hT (Fin.cons (fce q).1 fun _ => (fce q).2) rfl rfl
    change TT _ (pv i j) < 0 at this
    rw [TT_pv] at this
    exact absurd this (not_lt.2 (A_sign hn7 _).1)
  · by_cases hl : l' = l
    · subst hl
      have := hT (Fin.cons (fce q).1 fun _ => (fce q).2) rfl rfl
      change TT _ (emb l' (cap (fam q'.1).1 (fce q'))) < 0 at this
      rw [TT_emb] at this
      rw [Gen.fh_inj hn q' q (fce q) (neg_hole hn7 q' _ this) (centre_hole _ _)]
    · exfalso
      have := hT (Fin.cons (fce q).1 (Function.update (fun _ => (fce q).2) l' r)) rfl (by
        rw [Fin.cons_succ, Function.update_of_ne (Ne.symm hl)])
      change TT _ (emb l' (cap (fam q'.1).1 (fce q'))) < 0 at this
      rw [TT_emb, Fin.cons_zero, Fin.cons_succ, Function.update_self] at this
      exact Gen.fb_fv hn _ v q' (neg_hole hn7 q' _ this)

/-- the forced vectors have pairwise different directions -/
theorem bs_label (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (a b : Bs m n) (c : ℝ) (hc : 0 < c) (h : (bs b : Sp (m + 1)) = c • bs a) : b = a := by
  have hn7 : 7 ≤ n := by omega
  rcases a with ⟨i, j⟩ | ⟨l, q⟩
  · rcases b with ⟨i', j'⟩ | ⟨l, q⟩
    · have hT : ∀ t : Ce (m + 1) n, A (t i' - j') = c * A (t i - j) := fun t => by
        rw [← TT_pv, ← TT_pv, ← smul_eq_mul, ← map_smul]; exact congrArg (TT t) h
      have o2 := two_ne hn
      by_cases hi : i' = i
      · subst hi
        have z : ∀ u : ZMod n, (u = j' ∨ u = j' + 1) ↔ (u = j ∨ u = j + 1) := fun u => by
          have := hT (fun _ => u)
          rw [← sub_iff, ← sub_iff, ← (A_sign hn7 (u - j')).2, ← (A_sign hn7 (u - j)).2, this, mul_eq_zero]
          exact ⟨fun h => h.resolve_left hc.ne', .inr⟩
        have : j' = j := by
          rcases (z j').1 (.inl rfl) with e | e
          · exact e
          · rcases (z (j' + 1)).1 (.inr rfl) with e' | e'
            · exact absurd (by rw [e] at e'; linear_combination e') o2
            · exact add_right_cancel e'
        rw [this]
      · exfalso
        have e := hT (Function.update (fun _ => j) i' (j' + 3))
        rw [Function.update_self, Function.update_of_ne (Ne.symm hi), sub_self, (A_sign hn7 0).2.2 (.inl rfl), mul_zero, add_sub_cancel_left] at e
        rcases (A_sign hn7 3).2.1 e with e | e
        · exact small_ne hn 0 3 (by norm_num) (by norm_num) (by push_cast; exact e.symm)
        · exact o2 (by linear_combination e)
    · have h' : (bs (.inl (i, j)) : Sp (m + 1)) = c⁻¹ • bs (.inr (l, q)) := by rw [h, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      exact (cap_label hn h3 l q _ c⁻¹ (inv_pos.2 hc) h').symm
  · exact cap_label hn h3 l q b c hc h

/-! ## 3. Span and height -/

theorem bs_height (hn : 7 ≤ n) (hm : 1 ≤ m) (a : Bs m n) : 0 < (bs a : Sp (m + 1)).2 := by
  obtain ⟨l, b, rfl⟩ := pr_surj hm a
  rw [bs_pr, emb_snd]; exact Pair.g4_height hn b

/-- the forced vectors of one pair span R^5 -/
theorem g4_span (hn : 55 ≤ n) : Submodule.span ℝ (Set.range (g4 n)) = ⊤ := by
  rw [eq_top_iff, ← Gen.gspan_top hn (fun k : Fin 0 => k.elim0)]
  refine Submodule.span_mono ?_
  rintro _ ⟨a, rfl⟩
  rcases a with (i | j) | (a | k)
  · exact ⟨.inl (.inl i), rfl⟩
  · exact ⟨.inl (.inr j), rfl⟩
  · exact ⟨.inr a, rfl⟩
  · exact k.elim0

/-- the forced vectors span the space -/
theorem bs_span (hn : 55 ≤ n) (hm : 1 ≤ m) : Submodule.span ℝ (Set.range (bs : Bs m n → Sp (m + 1))) = ⊤ := by
  have he : ∀ (l : Fin m) (x : E5), emb l x ∈ Submodule.span ℝ (Set.range (bs : Bs m n → Sp (m + 1))) := by
    intro l x
    have hx : x ∈ Submodule.span ℝ (Set.range (g4 n)) := by rw [g4_span hn]; trivial
    have := Submodule.mem_map_of_mem (f := emb l) hx
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨pr l a, bs_pr l a⟩
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ i, ((Pi.single i (x.1 i), 0) : Sp (m + 1)) + (0, x.2) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum, add_zero]; exact (Finset.univ_sum_single x.1).symm
    · rw [Prod.snd_add, Prod.snd_sum]; simp
  rw [hx]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_) ?_
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨l, rfl⟩
    · have e : ((Pi.single 0 (x.1 0), 0) : Sp (m + 1)) = emb ⟨0, hm⟩ ![x.1 0 0, x.1 0 1, 0, 0, 0] := by
        have := emb_of_zero ⟨0, hm⟩ ((Pi.single 0 (x.1 0), 0) : Sp (m + 1)) (fun j _ => by
          show (Pi.single 0 (x.1 0) : Fin (m + 1) → Fin 2 → ℝ) j.succ = 0
          exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) _)
        rw [this]; congr 1
      rw [e]; exact he _ _
    · have e : ((Pi.single l.succ (x.1 l.succ), 0) : Sp (m + 1)) = emb l ![0, 0, x.1 l.succ 0, x.1 l.succ 1, 0] := by
        have := emb_of_zero l ((Pi.single l.succ (x.1 l.succ), 0) : Sp (m + 1)) (fun j hj => Pi.single_eq_of_ne (fun e => hj (Fin.succ_injective _ e)) _)
        rw [this]; congr 1
        simp
      rw [e]; exact he _ _
  · have e : ((0, x.2) : Sp (m + 1)) = emb ⟨0, hm⟩ ![0, 0, 0, 0, x.2] := by
      have := emb_of_zero ⟨0, hm⟩ ((0, x.2) : Sp (m + 1)) (fun j _ => rfl)
      rw [this]; congr 1
    rw [e]; exact he _ _

end

/-! ## 4. Exposed rays from a kernel lemma -/

/-- if the forms of the good cells at a vector determine its label, each vector is an exposed ray -/
theorem expo {ι σ E : Type} [Fintype σ] [AddCommGroup E] [Module ℝ E] (F : σ → Dual ℝ E) (x : ι → E) (V : σ → Prop) (hV : ∀ s, V s → ∀ a, 0 ≤ F s (x a))
    (hk : ∀ a b, (∀ s, V s → F s (x a) = 0 → F s (x b) = 0) → b = a) (a : ι) : ∃ H : Dual ℝ E, H (x a) = 0 ∧ ∀ b, b ≠ a → 0 < H (x b) := by
  classical
  let S : Finset σ := Finset.univ.filter fun s => V s ∧ F s (x a) = 0
  have hS : ∀ s, s ∈ S ↔ V s ∧ F s (x a) = 0 := fun s => by simp [S]
  refine ⟨∑ s ∈ S, F s, ?_, fun b hb => ?_⟩
  · rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun s hs => ((hS s).1 hs).2
  · rw [LinearMap.sum_apply]
    have nn : ∀ s ∈ S, 0 ≤ F s (x b) := fun s hs => hV s ((hS s).1 hs).1 b
    refine lt_of_le_of_ne (Finset.sum_nonneg nn) fun h0 => hb ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg nn).1 h0.symm
    exact hk a b fun s hv hi => h1 s ((hS s).2 ⟨hv, hi⟩)

end Krn

/-! ## 5. The theorems -/

section
variable {n : ℕ} [NeZero n]
variable {m : ℕ} {κ : Type}

/-- (R5) module PT4DimKernel. Text (2.2), even d. -/
theorem kernel_even (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w) (a : Vd m n κ) (y : Sp (m + 1))
    (h : ∀ t : Ce (m + 1) n, Vl w t → TT t (gd n w a) = 0 → TT t y = 0) : ∃ r : ℝ, y = r • gd n w a := by
  rcases a with a | k
  · obtain ⟨l, b, rfl⟩ := pr_surj hm a
    exact Krn.cross hn h3 l b y fun t ht hi => h t (ht.vl hn hm hw) ((bs_pr_zero (by omega) t l (Gen.fb_fv hn _ (ht l)) b).2 hi)
  · exact hw.ker k y h

/-- two listed vectors on one ray have the same label -/
theorem Krn.label_even (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w) (a b : Vd m n κ) (c : ℝ) (hc : 0 < c)
    (h : gd n w b = c • gd n w a) : b = a := by
  -- a general cap and a vector that is negative at one cell of its hole have the same label
  have caps : ∀ (k : κ) (b : Vd m n κ) (t : Ce (m + 1) n), TT t (w k) < 0 → TT t (gd n w b) < 0 → b = .inr k := by
    intro k b t h1 h2
    rcases b with b | k'
    · exact absurd h2 (not_lt.2 (bs_nonneg (by omega) hm t (Krn.fr_fv (hw.fr k t h1)) b))
    · rw [hw.dj k' k t h2 h1]
  have hT : ∀ t : Ce (m + 1) n, TT t (gd n w b) = c * TT t (gd n w a) := fun t => by rw [h, map_smul, smul_eq_mul]
  rcases a with a | k
  · rcases b with b | k
    · rw [Krn.bs_label hn h3 a b c hc h]
    · obtain ⟨t, ht⟩ := hw.ne k
      refine (caps k (.inl a) t ht ?_).symm
      have h' : TT t (w k) = c * TT t (gd n w (.inl a)) := hT t
      rw [h'] at ht
      by_contra hh
      exact absurd ht (not_lt.2 (mul_nonneg hc.le (not_lt.1 hh)))
  · obtain ⟨t, ht⟩ := hw.ne k
    exact caps k b t ht (by rw [hT]; exact mul_neg_of_pos_of_neg hc ht)

/-- (R5) module PT4DimKernel. Text (2.3), even d. -/
theorem hpoly_even (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w) : PU6.HPoly (gd n w) := by
  have hh : ∀ a, 0 < (gd n w a).2 := by
    rintro (a | k)
    · exact Krn.bs_height (by omega) hm a
    · exact hw.ht k
  refine ⟨?_, ⟨LinearMap.snd ℝ (Fin (m + 1) → Fin 2 → ℝ) ℝ, hh⟩, ?_⟩
  · rw [eq_top_iff, ← Krn.bs_span (n := n) hn hm]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨.inl a, rfl⟩
  · refine Krn.expo (fun t : Ce (m + 1) n => TT t) (gd n w) (Vl w) (fun t ht a => ?_) fun a b hab => ?_
    · rcases a with a | k
      · exact bs_nonneg (by omega) hm t ht.1 a
      · exact ht.2 k
    · obtain ⟨c, hc⟩ := kernel_even hn h3 hm hw a (gd n w b) hab
      have h4 : (gd n w b).2 = c * (gd n w a).2 := by rw [hc]; rfl
      have hb := hh b
      rw [h4] at hb
      exact Krn.label_even hn h3 hm hw a b c ((mul_pos_iff_of_pos_right (hh a)).1 hb) hc

end

end PT4.Dim

#print axioms PT4.Dim.kernel_even
#print axioms PT4.Dim.hpoly_even
