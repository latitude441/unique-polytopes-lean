/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

## Hand proof

This is the short proof of Proposition 12.7.

1. The vertices. Put h = N + M = 17a + 14b + 202. The caps of the set C_0 are 3(M - 1) + (M - 2) + (M - 3) = 5M - 8 caps for the rows, 5N - 8 caps for the columns and 3 level caps. This gives c = 5h - 13 caps. There are h + 2 functions v_t and u_r and 6ab caps in the copies. So f_0 = h + 2 + c + 6ab = 6ab + 102a + 84b + 1201.

2. Facets as points. Each facet Φ belongs to a point q = (y, y') of the product A x B of the two polygons with the vertices (k, k^2). Write w~(q) for the value of a function w there. It is non-negative at all vertices of the polytope, and it is 0 exactly at the vertices of Φ. The facet contains two of the v_t if y is a vertex of A, one if y is inside a side, and none if y is inside A. The same is true for y', B and the u_r.
 If q is a vertex of A x B, it belongs to a cell. This cell is open, because all caps are non-negative there.

3. Claim: every other facet has at most four vertices, except the 7ab facets with five vertices of Lemma 12.5. Let Φ be a facet whose point q is not a vertex of A x B.

4. No domino cap. Suppose that Φ contains a domino cap w. Each grid edge that leaves one of the two hole cells of w ends on the rim of w. So no edge of A x B has ends with opposite signs of w, and the section w~ = 0 of A x B has only rim cells as vertices. The point q is in the section, so its form is a convex combination of the forms of rim cells, which are open. All these forms are non-negative at all vertices. So each form with a positive weight is 0 on Φ. Its zero set is a facet that contains Φ, so it is Φ. Then q belongs to a cell. This is a contradiction.

5. The caps of Φ are negative at (y_1, y'_1). For a cap w in Φ we have w(y_1, y'_1) < w~(q) = 0, because y_2 >= y_1^2 and y'_2 >= (y'_1)^2, one of these is strict, and both quadratic coefficients of w are positive.

6. All caps of Φ belong to one copy if there are two of them. The regions w < 0 of the crosses and of the level caps lie in the boxes of Table 10.1, enlarged by 1/4 on each side. Indeed, the half axes of X, L_1, L_2 are (2, sqrt(4/3)), (sqrt(64/15), 8), (sqrt(256/15), 8), and those of X', L_3 are the same with the coordinates exchanged. They are less than 1/4 larger than the rims. The bounds of two different lines of the table differ by at least 1 in one coordinate. In one line, two centres of crosses differ by at least 3 along the short axis or by at least 4 along the long axis. So these regions are disjoint. They lie in the margins, and the regions of the copies lie outside the margins, in disjoint boxes.

7. At most two caps. The first nine sums of Lemma 12.2 (e) are positive. They exclude a pair in each set of three caps of a copy except R_1, R_2, W_2. The tenth sum excludes this set.

8. The facets with more than four vertices. By 2 and 7 such a facet has two caps and three of the functions v_t and u_r. So q is inside an edge of A x B. The two sides that join the first and the last vertex of A or B are excluded, because the caps of the copy are positive at both ends. So q is a point inside a grid edge at which two caps of a copy are 0. By Lemma 12.2 (d) it is one of the seven points of this copy. This proves the claim.

9. The count. The facet of an open cell has two v_t, two u_r and the caps with this cell in the rim. So it has one vertex more than four for each such cap. A level cap has ten rim cells, each other cap in C_0 has six, and a copy has sixteen. So
 f_03 <= 4 f_3 + 6c + 12 + 16ab + 7ab, and
 4(f_0 + f_3) - f_03 >= 4 f_0 - 6c - 12 - 23ab = ab - 6h + 22 = ab - 102a - 84b - 1190.

## Fidelity statement

The printed statement (Proposition 12.7):

For $P(a,b)$ we have $f_0=6ab+102a+84b+1201$ and

$$4(f_0+f_3)-f_{03}\ \ge\ ab-102a-84b-1190 .$$

The Lean statement and all differences:

- `prop_acncount_short` has the statement of `UniquePolytopes.prop_acncount`, word for word. The last line of this file checks this.
- `IsPab a b P` says that the family `P` is the list of the vertices of P(a, b), made as in the paper. `NmP a b` is the list of the names of the vertices.
- The statement holds for all a, b >= 0. The paper has a, b >= 1.
- The first part gives f_0. It says also that different names have different points, so the number of names is the number of vertices.
- f_3 is the number of the facets, that is, of the maximal proper faces. f_03 is the number of the pairs of a facet and a vertex on it. The inequality is stated for integers, so that differences are not cut off at 0.
- Step 4 in Lean is a small variation. The sum of the functions of Φ is non-negative at the cells, and it is linear on the section w~ = 0. It takes its least value on the section at a rim cell, and this value is at most its value 0 at q. So all functions of Φ are 0 at this rim cell. The text says the same with a convex combination.
- Step 6 in Lean uses boxes with coordinates that are multiples of 1/2.
- AI reader verdict: WEAKER. Missing from Proposition 12.7: the equation in part (a), where this theorem has one inequality, and part (b). `UniquePolytopes.Strength.flag_exact` has the equation, and `UniquePolytopes.Strength.every_integer_rational` has part (b).

## Results used

Facts from other parts of the library: the set C_0 with its sizes and rims (Lemma 10.3), Lemma 12.2, the facets of Lemma 12.5, the point of a facet (12.7), the vertices of the section of a product of two polygons by a cap without a sign change on an edge, the table of the boxes, the disjoint boxes of the copies, and the numbers of rim cells. Some of these facts are used also in the earlier Lean proof of this proposition. The final theorem of that proof is not used.
-/

namespace ShortProofs.FlagCount

open PT4.Red (T)
open PT4.Arith PT4.Acn
noncomputable section

private abbrev Names (a b : ℕ) := Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅
private abbrev Caps (a b : ℕ) := Kap (Gi a b) (17 * a + 1) (14 * b + 1) ∅
private abbrev Host (a b : ℕ) :=
  {c : Ix0 // c.Ok (17 * a + 1) (14 * b + 1) (∅ : Finset ℝ).card}
private abbrev Cell (a b : ℕ) :=
  ZMod (nn (17 * a + 1) ∅) × ZMod (mm (14 * b + 1))

private theorem names_count (a b : ℕ) :
    Nat.card (Names a b) = 6 * a * b + 102 * a + 84 * b + 1201 := by
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_zmod, Nat.card_zmod,
    nA_eq, mB_eq, PL.U3.host_card_eq]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  ring

private def corner (n : ℕ) (p : ℝ × ℝ) := ∃ t, t < n ∧ p = pt t

private theorem strict_inside {n m : ℕ} {p q : ℝ × ℝ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hp : PP n p) (hq : PP m q) (hv : ¬ (corner n p ∧ corner m q))
    (w : Ell) (hw : 0 < w.la ∧ 0 < w.mu) (hz : T p q w.vec = 0) :
    w.F p.1 q.1 < 0 := by
  rw [ell_T] at hz
  rcases not_and_or.mp hv with h | h
  · linarith only [hz, mul_pos hw.1 (sub_pos.mpr (PP_strict hn hp h)),
      mul_nonneg hw.2.le (sub_nonneg.mpr (PP_par hm hq))]
  · linarith only [hz, mul_nonneg hw.1.le (sub_nonneg.mpr (PP_par hn hp)),
      mul_pos hw.2 (sub_pos.mpr (PP_strict hm hq h))]

-- Convert the squared radius estimate to the half-unit intervals used by IB.
private theorem band {x c : ℝ} (i k : ℤ) (r : ℝ) (hi : c = i)
    (hk : 0 ≤ k) (hr : r ^ 2 ≤ ((k : ℝ) / 2) ^ 2) (hx : (x - c) ^ 2 < r ^ 2) :
    2 * i - k ≤ ⌊2 * x⌋ ∧ ⌊2 * x⌋ ≤ 2 * i + k - 1 :=
  fl i hi hk (hx.trans_le hr)

private theorem quarter_box {n m : ℕ} {d : Ix0} {x z : ℝ}
    (hd : ¬ Dom d) (h : (cap0 n m ∅ d).F x z < 0) :
    IB n m ⌊2 * x⌋ ⌊2 * z⌋ d := by
  cases d with
  | rdom _ _ => exact (hd trivial).elim
  | rD _ => exact (hd trivial).elim
  | cdom _ _ => exact (hd trivial).elim
  | cD _ => exact (hd trivial).elim
  | rX j =>
    let i := PR n m j + 24 + 3 * (j % 4)
    change (eX' i j).F x z < 0 at h
    rw [shX'] at h
    obtain ⟨u, v⟩ := band (x := x) (c := i) i 3 (5/4) (by push_cast <;> rfl)
      (by norm_num) (by norm_num) (by linarith [sq_nonneg (z - (j : ℝ))])
    obtain ⟨s, t⟩ := band (x := z) (c := j) j 4 2 (by push_cast <;> rfl)
      (by norm_num) (by norm_num) (by linarith [sq_nonneg (x - (i : ℝ))])
    exact ⟨u, v, s, t⟩
  | cX i =>
    let j := PC n m i + 24 + 3 * (i % 4)
    change (eX i j).F x z < 0 at h
    rw [shX] at h
    obtain ⟨u, v⟩ := band (x := x) (c := i) i 4 2 (by push_cast <;> rfl)
      (by norm_num) (by norm_num) (by linarith [sq_nonneg (z - (j : ℝ))])
    obtain ⟨s, t⟩ := band (x := z) (c := j) j 3 (5/4) (by push_cast <;> rfl)
      (by norm_num) (by norm_num) (by linarith [sq_nonneg (x - (i : ℝ))])
    exact ⟨u, v, s, t⟩
  | L1 =>
    change 15 * (x - ((n : ℝ) + 40)) ^ 2 + 1 * (z - ((m : ℝ) + 45)) ^ 2 - 64 < 0 at h
    obtain ⟨u, v⟩ := band (x := x) (c := n + 40) (n + 40) 6 (9/4) (by push_cast <;> rfl)
      (by norm_num) (by norm_num) (by linarith [sq_nonneg (z - ((m : ℝ) + 45))])
    obtain ⟨s, t⟩ := band (x := z) (c := m + 45) (m + 45) 16 8 (by push_cast <;> rfl)
      (by norm_num) (by norm_num) (by linarith [sq_nonneg (x - ((n : ℝ) + 40))])
    exact ⟨u, v, s, t⟩
  | L2 =>
    change 15 * (x - ((n : ℝ) + 48)) ^ 2 + 4 * (z - ((m : ℝ) + 45)) ^ 2 - 256 < 0 at h
    obtain ⟨u, v⟩ := band (x := x) (c := n + 48) (n + 48) 10 (17/4) (by push_cast <;> rfl)
      (by norm_num) (by norm_num) (by linarith [sq_nonneg (z - ((m : ℝ) + 45))])
    obtain ⟨s, t⟩ := band (x := z) (c := m + 45) (m + 45) 16 8 (by push_cast <;> rfl)
      (by norm_num) (by norm_num) (by linarith [sq_nonneg (x - ((n : ℝ) + 48))])
    exact ⟨u, v, s, t⟩
  | L3 =>
    change 1 * (x - ((n : ℝ) + 47)) ^ 2 + 15 * (z - ((m : ℝ) + 56)) ^ 2 - 64 < 0 at h
    obtain ⟨u, v⟩ := band (x := x) (c := n + 47) (n + 47) 16 8 (by push_cast <;> rfl)
      (by norm_num) (by norm_num) (by linarith [sq_nonneg (z - ((m : ℝ) + 56))])
    obtain ⟨s, t⟩ := band (x := z) (c := m + 56) (m + 56) 6 (9/4) (by push_cast <;> rfl)
      (by norm_num) (by norm_num) (by linarith [sq_nonneg (x - ((n : ℝ) + 47))])
    exact ⟨u, v, s, t⟩

variable {a b : ℕ}

private def cellSet (x : Cell a b) : Set (Names a b) :=
  {v | Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) x.1 x.2 v}

private def markedSet (s : Gs a b) : Set (Names a b) :=
  {v | SI pk pr p1 p2 s v}

private def onFace (Z : Set (Names a b)) : Set (Caps a b) :=
  {c | Sum.inr (Sum.inr c) ∈ Z}

private theorem caps_in_copy {S : Set (Caps a b)} {x z : ℝ}
    (inside : ∀ c ∈ S, (cap (17 * a + 1) (14 * b + 1) ∅ (gad a b) c).F x z < 0)
    (nd : ∀ d : Host a b, Sum.inr d ∈ S → ¬ Dom d.1)
    (many : 1 < S.ncard) :
    S.ncard ≤ 2 ∧ ∃ (i : Fin a) (j : Fin b) (k l : Fin 6),
      k ≠ l ∧ Sum.inl (i,j,k) ∈ S ∧ Sum.inl (i,j,l) ∈ S := by
  have box : ∀ d : Host a b, Sum.inr d ∈ S →
      IB (17 * a + 1) (14 * b + 1) ⌊2*x⌋ ⌊2*z⌋ d.1 :=
    fun d hd => quarter_box (nd d hd) (inside _ hd)
  have gneg : ∀ g : Gi a b, Sum.inl g ∈ S →
      Pr g.2.2 (x - (12 + 17 * (g.1 : ℕ))) (z - (6 + 14 * (g.2.1 : ℕ))) ≤ 0 := by
    intro g hg
    rw [← gad_F g]
    exact (inside _ hg).le
  have onlyG : ∀ d : Host a b, Sum.inr d ∉ S := by
    intro d hd
    have B := box d hd
    have unique : ∀ c ∈ S, c = Sum.inr d := by
      rintro (g | e) h
      · have neg : (gad a b g).F x z < 0 := inside _ h
        exfalso
        refine (not_lt.mpr neg.le) ((gad_sys a b).I1 g x z ?_)
        rcases ib_out B with h1 | h2
        · left
          rw [Int.le_floor] at h1
          push_cast at h1 ⊢
          linarith
        · right
          rw [Int.le_floor] at h2
          push_cast at h2 ⊢
          linarith
      · exact congrArg Sum.inr (Subtype.ext (ib_sep (box e h) B))
    apply (not_le.mpr many)
    rw [Set.ncard_le_one_iff]
    intro c e hc he
    exact (unique c hc).trans (unique e he).symm
  rw [Set.one_lt_ncard_iff] at many
  obtain ⟨c, d, hc, hd, hcd⟩ := many
  rcases c with ⟨i,j,k⟩ | c
  · have allG : ∀ e ∈ S, ∃ l : Fin 6, e = Sum.inl (i,j,l) := by
      rintro (⟨i',j',l⟩ | e) he
      · obtain ⟨hi,hj⟩ := same_copy (i,j,k) (i',j',l) (gneg _ hc) (gneg _ he)
        change i = i' at hi
        change j = j' at hj
        exact ⟨l, by rw [hi,hj]⟩
      · exact (onlyG e he).elim
    obtain ⟨l,rfl⟩ := allG d hd
    have hkl : k ≠ l := fun h => hcd (by rw [h])
    refine ⟨?_, i, j, k, l, hkl, hc, hd⟩
    by_contra h
    rw [not_le, Set.two_lt_ncard_iff] at h
    obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := h
    obtain ⟨r,rfl⟩ := allG u hu
    obtain ⟨s,rfl⟩ := allG v hv
    obtain ⟨t,rfl⟩ := allG w hw
    exact no3 (show r ≠ s from fun e => huv (by rw [e]))
      (show r ≠ t from fun e => huw (by rw [e]))
      (show s ≠ t from fun e => hvw (by rw [e]))
      (gneg (i,j,r) hu) (gneg (i,j,s) hv) (gneg (i,j,t) hw)
  · exact (onlyG c hc).elim

private def supportsAt (Z : Set (Names a b)) (p q : ℝ × ℝ) : Prop :=
  ∀ v, 0 ≤ T p q (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) v) ∧
    (T p q (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) v) = 0 ↔ v ∈ Z)

private theorem corner_cell {Z : Set (Names a b)} {t r : ℕ}
    (ht : t < nn (17 * a + 1) ∅) (hr : r < mm (14 * b + 1))
    (h : supportsAt Z (pt t) (pt r)) : ∃ x : Cell a b, Z = cellSet x := by
  let x : Cell a b := (t, r)
  have tx : x.1.val = t := ZMod.val_natCast_of_lt ht
  have rx : x.2.val = r := ZMod.val_natCast_of_lt hr
  have o : ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) x.1 x.2 := by
    intro c
    unfold PT4.Arith.val
    rw [tx, rx, col0 ht, ← T_vec]
    exact (h (.inr (.inr c))).1
  refine ⟨x, Set.ext fun v => ?_⟩
  change v ∈ Z ↔ Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) x.1 x.2 v
  rw [← (h v).2, ← (PT4.Acn.form_val (gad_sys a b) o v).2]
  unfold TT
  rw [tx, rx, col0 ht]

-- Minimize the sum of the incident forms on the domino section.
private theorem domino_cell {Z : Set (Names a b)} (hf : PT4Fin.IsFacet (acn a b) Z)
    {p q : ℝ × ℝ} (hp : PP (nn (17 * a + 1) ∅) p) (hq : PP (mm (14 * b + 1)) q)
    (h : supportsAt Z p q) (d : Host a b) (hd : Sum.inr d ∈ onFace Z) (dom : Dom d.1) :
    ∃ x : Cell a b, Z = cellSet x := by
  classical
  let : Fintype (Names a b) := Fintype.ofFinite _
  let V := vec (17 * a + 1) (14 * b + 1) ∅ (gad a b)
  let D := Finset.univ.filter (fun v : Names a b => v ∈ Z)
  have hz : T p q (cap0 (17 * a + 1) (14 * b + 1) ∅ d.1).vec = 0 :=
    (h (.inr (.inr (.inr d)))).2.mpr hd
  obtain ⟨hrow,hcol⟩ := host_N d dom
  obtain ⟨t,r,ht,hr,zero,le⟩ := rimmin (n := nn (17 * a + 1) ∅) (m := mm (14 * b + 1))
    (by rw [nA_eq]; omega) (by rw [mB_eq]; omega)
    (cap0 (17 * a + 1) (14 * b + 1) ∅ d.1).vec (∑ v ∈ D, V v)
    (fun i j k e _ => by rw [T_vec, T_vec]; exact hrow i j k e)
    (fun i j k e _ => by rw [T_vec, T_vec]; exact hcol i j k e) hp hq hz
  let x : Cell a b := (t, r)
  have tx : x.1.val = t := ZMod.val_natCast_of_lt ht
  have rx : x.2.val = r := ZMod.val_natCast_of_lt hr
  have o : ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) x.1 x.2 := by
    apply PT4.Acn.rim_ok (gad_sys a b) (.inr d)
    change (cap0 (17 * a + 1) (14 * b + 1) ∅ d.1).F (col (17 * a + 1) ∅ x.1.val) x.2.val = 0
    rw [tx, rx, col0 ht, ← T_vec]
    exact zero
  have atRim (v : Names a b) : 0 ≤ T (pt t) (pt r) (V v) ∧
      (T (pt t) (pt r) (V v) = 0 ↔ v ∈ cellSet x) := by
    have hv := PT4.Acn.form_val (gad_sys a b) o v
    unfold TT at hv
    rw [tx, rx, col0 ht] at hv
    exact hv
  have linear (u w : ℝ × ℝ) :
      T u w (∑ v ∈ D, V v) = ∑ v ∈ D, T u w (V v) := map_sum (TL u w) _ _
  have vanish : ∑ v ∈ D, T p q (V v) = 0 :=
    Finset.sum_eq_zero fun v hv => (h v).2.mpr (Finset.mem_filter.mp hv).2
  rw [linear, linear, vanish] at le
  have nnr : ∀ v ∈ D, 0 ≤ T (pt t) (pt r) (V v) := fun v _ => (atRim v).1
  have each := (Finset.sum_eq_zero_iff_of_nonneg nnr).mp
    (le_antisymm le (Finset.sum_nonneg nnr))
  have sub : Z ⊆ cellSet x := fun v hv =>
    (atRim v).2.mp (each v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))
  exact ⟨x, ((hf.2.2 _ (face_cell (gad_sys a b) o) sub).resolve_right
    (inc_ne_univ x.1 x.2)).symm⟩

private theorem side_bound {n : ℕ} [NeZero n] {p : ℝ × ℝ}
    (hn : 3 ≤ n) (hp : PP n p) (h : ¬ corner n p) :
    {i : ZMod n | sv n i.val p = 0}.ncard ≤ 1 := by
  rcases PP_cases hn hp with hv | ⟨i,j,u,e,h0,h1,rfl⟩ | hi
  · exact (h hv).elim
  · exact sides_le1 hn e h0 h1
  · rw [sides_0 hi]; omega

private theorem large_facet {Z : Set (Names a b)} (hf : PT4Fin.IsFacet (acn a b) Z)
    (large : 4 < Z.ncard) :
    (∃ x : Cell a b, Z = cellSet x) ∨ ∃ s : Gs a b, Z = markedSet s := by
  have hn : 3 ≤ nn (17 * a + 1) ∅ := by rw [nA_eq]; omega
  have hm : 3 ≤ mm (14 * b + 1) := by rw [mB_eq]; omega
  obtain ⟨p,q,hp,hq,ev⟩ := point_of (gad_sys a b) hf.1 hf.2.1
  by_cases cell : ∃ x : Cell a b, Z = cellSet x
  · exact Or.inl cell
  right
  have away : ¬ (corner (nn (17 * a + 1) ∅) p ∧ corner (mm (14 * b + 1)) q) := by
    rintro ⟨⟨t,ht,rfl⟩,r,hr,rfl⟩
    exact cell (corner_cell ht hr ev)
  have nd : ∀ d : Host a b, Sum.inr d ∈ onFace Z → ¬ Dom d.1 :=
    fun d hd dom => cell (domino_cell hf hp hq ev d hd dom)
  have inside : ∀ c ∈ onFace Z,
      (cap (17 * a + 1) (14 * b + 1) ∅ (gad a b) c).F p.1 q.1 < 0 :=
    fun c hc => strict_inside hn hm hp hq away _ (PT4.Acn.cap_pos (gad_sys a b) c)
      ((ev (.inr (.inr c))).2.mpr hc)
  have total : Z.ncard =
      {i : ZMod (nn (17 * a + 1) ∅) | sv (nn (17 * a + 1) ∅) i.val p = 0}.ncard +
      ({j : ZMod (mm (14 * b + 1)) | sv (mm (14 * b + 1)) j.val q = 0}.ncard +
        (onFace Z).ncard) := by
    rw [ncard_split Z]
    have ha : {i | (Sum.inl i : Names a b) ∈ Z} =
        {i : ZMod (nn (17 * a + 1) ∅) | sv (nn (17 * a + 1) ∅) i.val p = 0} := by
      ext i
      simp only [Set.mem_setOf_eq, ← (ev (.inl i)).2, T_inl]
    have hb : {j | (Sum.inr (Sum.inl j) : Names a b) ∈ Z} =
        {j : ZMod (mm (14 * b + 1)) | sv (mm (14 * b + 1)) j.val q = 0} := by
      ext j
      simp only [Set.mem_setOf_eq, ← (ev (.inr (.inl j))).2, T_inr]
    rw [ha,hb] <;> rfl
  have a2 := sides_le2 hn hp
  have b2 := sides_le2 hm hq
  have many : 1 < (onFace Z).ncard := by
    rcases not_and_or.mp away with h | h
    · have := side_bound hn hp h
      omega
    · have := side_bound hm hq h
      omega
  obtain ⟨c2,i,j,k,l,hkl,hk,hl⟩ := caps_in_copy inside nd many
  have zk : T p q (gad a b (i,j,k)).vec = 0 :=
    (ev (.inr (.inr (.inl (i,j,k))))).2.mpr hk
  have zl : T p q (gad a b (i,j,l)).vec = 0 :=
    (ev (.inr (.inr (.inl (i,j,l))))).2.mpr hl
  -- Three sides force a vertex in one factor and an open side in the other.
  rcases PP_cases hn hp with ⟨t,ht,et⟩ | ⟨c,d,u,e,h0,h1,ep⟩ | h
  · rcases PP_cases hm hq with ⟨r,hr,er⟩ | ⟨c,d,u,e,h0,h1,eq⟩ | h
    · exact (away ⟨⟨t,ht,et⟩,r,hr,er⟩).elim
    · rw [et,eq] at zk zl
      exact (edge_col i j hkl e h0 h1 zk zl).elim
    · rw [sides_0 h] at total
      omega
  · have cq : corner (mm (14 * b + 1)) q := by
      by_contra h
      have left := sides_le1 hn e h0 h1
      rw [← ep] at left
      have right := side_bound hm hq h
      omega
    obtain ⟨r,hr,er⟩ := cq
    rw [ep,er] at zk zl
    obtain ⟨m,mc,md,mr,mu⟩ := edge_row i j hkl e h0 h1 zk zl
    have pe : p = spt (px (i,j,m)) (pk (i,j,m)) := by
      rw [ep, md, pk_px, mu, mc]
      refine Prod.ext ?_ ?_ <;> simp only [mx, pt, spt] <;> push_cast <;> ring
    refine ⟨(i,j,m), Set.ext fun v => ?_⟩
    change v ∈ Z ↔ SI pk pr p1 p2 (i,j,m) v
    rw [← (ev v).2, ← (spec_val (gad_spc a b) (i,j,m) v).2, pe, er, mr]
  · rw [sides_0 h] at total
    omega

-- A label determines its facet, so even overlapping lists of labels work.
private theorem incidence_le {V L : Type} [Finite V] [Fintype L]
    (P : Set V → Prop) (face : L → Set V) (weight : L → ℕ)
    (cover : ∀ Z, P Z → 4 < Z.ncard → ∃ l, face l = Z ∧ Z.ncard ≤ 4 + weight l) :
    Nat.card {p : {Z : Set V // P Z} × V // p.2 ∈ p.1.1} ≤
      4 * Nat.card {Z : Set V // P Z} + ∑ l, weight l := by
  classical
  let : Fintype {Z : Set V // P Z} := Fintype.ofFinite _
  let pay (F : {Z : Set V // P Z}) (l : L) := if face l = F.val then weight l else 0
  have bound (F : {Z : Set V // P Z}) : F.val.ncard ≤ 4 + ∑ l, pay F l := by
    by_cases h : 4 < F.val.ncard
    · obtain ⟨l,e,hl⟩ := cover F.val F.property h
      have hpay : pay F l = weight l := if_pos e
      have hs := Finset.single_le_sum (f := pay F) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)
      rw [hpay] at hs
      exact hl.trans (Nat.add_le_add_left hs 4)
    · omega
  have paid : (∑ F, ∑ l, pay F l) ≤ ∑ l, weight l := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun l _ => sum_inj (f := fun F : {Z : Set V // P Z} => F.val)
      Subtype.val_injective (face l) (weight l)
  have count : Nat.card {p : {Z : Set V // P Z} × V // p.2 ∈ p.1.1} =
      ∑ F : {Z : Set V // P Z}, F.val.ncard := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      fun (F : {Z : Set V // P Z}) (v : V) => v ∈ F.val), Nat.card_sigma]
    rfl
  rw [count, Nat.card_eq_fintype_card (α := {Z : Set V // P Z})]
  refine (Finset.sum_le_sum fun F _ => bound F).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  exact Nat.add_le_add_left paid _

open Classical in
private def multiplicity [Fintype (Caps a b)] (x : Cell a b) : ℕ :=
  ∑ c : Caps a b, if rim (17 * a + 1) (14 * b + 1) ∅ (gad a b) c x.1 x.2 then 1 else 0

private theorem rim_total (a b : ℕ) [Fintype (Host a b)] :
    (∑ x : Cell a b, multiplicity x) ≤
      16 * (a * b) + (6 * Fintype.card (Host a b) + 12) := by
  classical
  unfold multiplicity
  rw [Finset.sum_comm, Fintype.sum_sum_type]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum (g := fun g : Gi a b => if (g.2.2 : ℕ) < 4 then 4 else 0)
      fun g _ => ?_).trans ?_
    · rw [← ncard_sum]
      exact rim_gad g
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_six, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact le_of_eq (by simp; ring)
  · refine (Finset.sum_le_sum (g := fun d : Host a b => 6 + xw d.val)
      fun d _ => ?_).trans ?_
    · rw [← ncard_sum]
      exact rim_host d
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      exact Nat.add_le_add_left (xw_sum _ Subtype.val_injective) _

private theorem excess (a b : ℕ) :
    Nat.card {p : {Z : Set (Names a b) // PT4Fin.IsFacet (acn a b) Z} × Names a b //
      p.2 ∈ p.1.1} ≤
    4 * Nat.card {Z : Set (Names a b) // PT4Fin.IsFacet (acn a b) Z} +
      (16 * (a * b) + (6 * Nat.card (Host a b) + 12) + 7 * (a * b)) := by
  classical
  let : Fintype (Host a b) := Fintype.ofFinite _
  let face : Cell a b ⊕ Gs a b → Set (Names a b) := Sum.elim cellSet markedSet
  let weight : Cell a b ⊕ Gs a b → ℕ := Sum.elim multiplicity (fun _ => 1)
  have cover : ∀ Z, PT4Fin.IsFacet (acn a b) Z → 4 < Z.ncard →
      ∃ l, face l = Z ∧ Z.ncard ≤ 4 + weight l := by
    intro Z hf hz
    rcases large_facet hf hz with ⟨x,rfl⟩ | ⟨s,rfl⟩
    · exact ⟨.inl x, rfl, inc_card x.1 x.2⟩
    · exact ⟨.inr s, rfl, si_card s⟩
  refine (incidence_le _ face weight cover).trans (Nat.add_le_add_left ?_ _)
  rw [Fintype.sum_sum_type, Nat.card_eq_fintype_card (α := Host a b)]
  change (∑ x : Cell a b, multiplicity x) + (∑ _s : Gs a b, (1 : ℕ)) ≤ _
  refine add_le_add (rim_total a b) (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul, mul_one]
  ring

open PT4.PapForm PL.U3

theorem prop_acncount_short (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) :
    (Nat.card (NmP a b) = 6 * a * b + 102 * a + 84 * b + 1201 ∧ Function.Injective P) ∧
    (a * b : ℤ) - 102 * a - 84 * b - 1190 ≤
      4 * ((Nat.card (NmP a b) : ℤ) + Nat.card {Z : Set (NmP a b) // PT4Fin.IsFacet P Z}) - Nat.card {p : {Z : Set (NmP a b) // PT4Fin.IsFacet P Z} × NmP a b // p.2 ∈ p.1.1} := by
  have iso := proj_combIso (model_proj hP.isModel)
  have vertices := (Nat.card_congr (ren a b)).symm.trans (names_count a b)
  refine ⟨⟨vertices, hP.isModel.1.2.injective⟩, ?_⟩
  have h := excess a b
  unfold Host at h
  rw [host_card_eq, comb_f3 iso, comb_f03 iso] at h
  rw [vertices]
  have hi : ((_ : ℕ) : ℤ) ≤ _ := Int.ofNat_le.2 h
  push_cast at hi ⊢
  linarith only [hi]

end
end ShortProofs.FlagCount

/-! Lean checks here that this is the statement of the theorem of `Statements.lean`, word for word. -/

example : type_of% @UniquePolytopes.prop_acncount := @ShortProofs.FlagCount.prop_acncount_short
