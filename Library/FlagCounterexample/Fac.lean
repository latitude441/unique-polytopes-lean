/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagCounterexample.FacB

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file serves Section 12 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" (the facets of the polytope).

Objects. The grid is the one of the layout with X empty: columns 0, ..., N1 + 100 and rows 0, ..., M1 + 100, the caps C_i near the origin and the host caps. Up to a positive factor and a translation by integers, a host cap is one of seven integer functions Hz_k(u,v) = a u^2 + b v^2 + p u + q v + s with (a,b,p,q,s) = (1,2,-1,0,-2), (2,1,0,-1,-2) (dominoes), (1,3,0,0,-4), (3,1,0,0,-4) (kind X), (15,1,0,0,-64), (15,4,0,0,-256), (1,15,0,0,-64) (large caps). The integer points where Hz_k is negative (the hole) have a box hb. Two convex polygons are used: P(n) is the polygon in R^2 with the vertices (t, t^2), t = 0, ..., n-1. For p, q in R^2 the form T_(p,q) on R^5 sends (e_0, ..., e_4) to e_0 + e_1 p_1 + e_2 p_2 + e_3 q_1 + e_4 q_2; so at the point (t, t^2), (r, r^2) it is the form of the cell (t,r).

The host caps.
hz_box: if |u| or |v| is 9 or more, completing the square in Hz_k shows that the value is positive; so Hz_k(u,v) <= 0 forces |u|, |v| <= 8.
host_shape: for each allowed host name its definition gives the shape k, the integer place (i,j) and the positive factor. The domino names have the first two shapes. The box of the hole, moved to (i,j), is inside 1..N1+99 and 1..M1+99.
fl: if (x - I)^2 < (k/2)^2, then 2I - k < 2x < 2I + k, and the integer part of 2x is between 2I - k and 2I + k - 1.
big_box: for a host cap that is not a domino, the ellipse where it is negative is inside a rectangle with half-integer sides; fl gives the list IB of the possible pairs (floor 2x, floor 2z). ib_out: each such pair has 2 N1 <= floor 2x or 2 M1 <= floor 2z. ib_sep: the rectangles of two different names have no common pair, by integer arithmetic on the places. The last two say that the ellipses of the large caps and of the caps of kind X are disjoint, also at real points.

host_facet. Let p be in P(nn) and q in P(mm), let the form T_(p,q) be >= 0 at all vertex vectors, and let Z be its zero set, which contains a domino host cap d. A domino cap has no strict change of sign along an edge of the grid, also not along the closing edges between the last and the first column or row: the neighbours of a cell of its hole have values <= 0 (lemmas hz_neg and host_N, from hz_box and a finite integer table).
Lemma rimmin: let D be the vector of d and E the sum of the vectors of the elements of Z. The set of the pairs (p',q') in the product of the two polygons with T_(p',q')(D) = 0 is compact and contains (p,q). Take the least value of T_(p',q')(E) on it, and an extreme point (p',q') of the compact set where this least value is taken. There is no direction in which one can move both ways inside the set and keep both polygon conditions and T(D) = 0. If both p' and q' could be moved inside their polygons, or one of them were inside its polygon, there would be such a direction. So one of p', q' is a vertex and the other is a vertex or inside a side. In the second case the value 0 of T(D) is a proper mean of the values at the two ends of the side; these are both 0, which gives a direction, or have strictly different signs, which the first remark excludes. So p' = (t, t^2) and q' = (r, r^2) for a cell (t,r) at which d is 0, and the value of E there is at most its value at (p,q), which is 0.
The cell (t,r) is a rim cell of d, so it is ok, and its form is >= 0 at all vertex vectors. The sum of its values over Z is <= 0, so all these values are 0. This says that each element of Z is incident with (t,r).

The hypothesis Sys on the caps C_i says: the coefficients of x^2 and z^2 are positive; C_i > 0 if x >= N1 or z >= M1; at a point of the small grid (columns 0..N1, rows 0..M1) where some C_i is 0 all C_j are >= 0; and a cap C_i with the property K is known up to a factor from its zeros on the small grid.

The six functions of the gadget. The gadget caps are translates of six integer functions Pr_k(x,z) = a_k x^2 + b_k z^2 + c_k x + d_k z + s_k, k = 0, ..., 5, with values Pz_k at integers.
mk_T: put p = (p_1, p_2) and q = (q_1, q_2). Expanding the function moved to (x0, z0), the terms p_2 and q_2 stand in the place of p_1^2 and q_1^2; this gives the formula with the two corrections a_k (p_2 - p_1^2) and b_k (q_2 - q_1^2).
posW: there are ten vectors of non-negative integer weights (rows (1,0,1,0,0,0), (1,0,0,3,0,0), (4,0,0,0,1,0), (0,1,1,0,0,0), (0,1,0,1,0,0), (0,2,0,0,1,0), (0,0,1,1,0,0), (0,0,2,0,0,1), (0,0,0,3,0,1), (1,1,0,0,0,1)) such that the weighted sum of the functions Pr_k is positive on the whole plane. For each row one completes the squares in x and z and the remaining constant is positive.
no3: each set of three different indices contains the support of one of the ten rows (a finite check). If the three functions were all <= 0 at a real point, the weighted sum would be <= 0 there, against posW.
tabE, tabF, tabZ: finite tables of integer values, each checked by evaluation over the printed range of u and v. tabE treats horizontal edges, tabF vertical edges, and tabZ zeros at integer points.

=== STATEMENTS
* hz_box : For each of the seven shapes k and all integers u, v: if Hz_k(u,v) <= 0 then -8 <= u <= 8 and -8 <= v <= 8.
  Reader verdict: FAITHFUL
* host_shape : Let X be empty. For each allowed host name d there are a shape k (one of seven), integers i, j and a real number c > 0 such that the host cap at (column t, r) is c Hz_k(t - i, r - j) for all natural numbers t, r; the box of the hole of the shape, moved by (i,j), is inside 1..N1+99 and 1..M1+99; k < 4 or d is one of the three large caps L1, L2, L3; and k < 2 if d is a domino name.
  Reader verdict: FAITHFUL
* fl : For real x, c and integers k, I with c = I, k >= 0 and (x - c)^2 < (k/2)^2: 2I - k <= floor(2x) <= 2I + k - 1.
  Reader verdict: FAITHFUL
* big_box : For a host name d that is not a domino name (allowed or not, X empty) and real x, z: if the function of the cap d is negative at (x,z), then the pair (floor 2x, floor 2z) is in the list IB of d.
  Reader verdict: FAITHFUL
* ib_out : If (y,w) is in the list IB of a host name, then 2 N1 <= y or 2 M1 <= w.
  Reader verdict: FAITHFUL
* ib_sep : If (y,w) is in the lists IB of the host names d and d', then d = d'.
  Reader verdict: FAITHFUL
* host_facet : Let the index type of the caps C be finite, let the system hypothesis Sys hold for N1, M1, X empty, C, K, let Z be a set of vertex names, p a point of the polygon with nn and q a point of the polygon with mm vertices (all side functions >= 0), such that for each vertex name v the form T_(p,q) is >= 0 at the vector of v, and is 0 if and only if v is in Z. If Z contains an allowed domino host cap d, then there is an ok cell (t,r) such that each element of Z is incident with (t,r).
  Reader verdict: FAITHFUL
* mk_T : For each of the six gadget functions k, real x0, z0 and p, q in R^2: T_(p,q) of the vector of the function k moved to (x0,z0) is Pr_k(p_1 - x0, q_1 - z0) + a_k (p_2 - p_1^2) + b_k (q_2 - q_1^2), where a_k and b_k are the coefficients of x^2 and z^2 in Pr_k.
  Reader verdict: FAITHFUL
* posW : For each of the ten weight rows and all real x, z the weighted sum of the six functions Pr_k(x,z) is > 0.
  Reader verdict: FAITHFUL
* no3 : For three pairwise different indices of the six gadget functions and real x, z it is impossible that all three functions are <= 0 at (x,z).
  Reader verdict: FAITHFUL
* tabE : For different indices k, k' of the six functions, u in 0..16, v in 0..13, with a = u - 11 and b = v - 5: if Pz_k(a,b) Pz_k(a+1,b) < 0 and Pz_k(a,b) Pz_k'(a+1,b) = Pz_k(a+1,b) Pz_k'(a,b), then (a,b) is one of the seven places (0,0), (-2,3), (1,4), (-2,4), (-1,5), (1,0), (-2,1), and k is one of the two indices listed for this place, which are in this order {4,5}, {4,5}, {4,5}, {0,5}, {1,5}, {2,4}, {3,4} (indices 0..5).
  Reader verdict: FAITHFUL
* tabF : For different indices k, k', u in 0..15, v in 0..14, with a = u - 10 and b = v - 6: if Pz_k(a,b) Pz_k(a,b+1) < 0 and Pz_k'(a,b) Pz_k'(a,b+1) < 0, then Pz_k(a,b) Pz_k'(a,b+1) is not Pz_k(a,b+1) Pz_k'(a,b).
  Reader verdict: FAITHFUL
* tabZ : For each index k, u in 0..15, v in 0..13, with a = u - 10 and b = v - 5: if Pz_k(a,b) = 0 then Pz_k(a+1,b) and Pz_k(a,b+1) are not 0.
  Reader verdict: FAITHFUL
-/

open Module PT4.Red PT4.Arith Topology

namespace PT4.Acn

/-! ## 1. The host caps: seven shapes -/

/-- the shapes of D, D', X, X', L1, L2, L3: coefficients (al, be, p, q, s) -/
def hs : Fin 7 → Fin 5 → ℤ :=
  ![![1, 2, -1, 0, -2], ![2, 1, 0, -1, -2], ![1, 3, 0, 0, -4], ![3, 1, 0, 0, -4], ![15, 1, 0, 0, -64], ![15, 4, 0, 0, -256], ![1, 15, 0, 0, -64]]
def Hz (κ : Fin 7) (u v : ℤ) : ℤ := hs κ 0 * u ^ 2 + hs κ 1 * v ^ 2 + hs κ 2 * u + hs κ 3 * v + hs κ 4
/-- the box of the hole -/
def hb : Fin 7 → Fin 4 → ℤ := ![![0, 1, 0, 0], ![0, 0, 0, 1], ![-1, 1, -1, 1], ![-1, 1, -1, 1], ![-2, 2, -7, 7], ![-4, 4, -7, 7], ![-7, 7, -2, 2]]

theorem tabH : ∀ κ : Fin 7, 0 < hs κ 0 ∧ 0 < hs κ 1 ∧ 0 ≤ 18 * hs κ 0 + hs κ 2 ∧ -18 * hs κ 0 + hs κ 2 ≤ 0 ∧ 0 ≤ 18 * hs κ 1 + hs κ 3 ∧ -18 * hs κ 1 + hs κ 3 ≤ 0 ∧
    hs κ 3 ^ 2 < 4 * hs κ 1 * (hs κ 0 * 9 ^ 2 + hs κ 2 * 9 + hs κ 4) ∧ hs κ 3 ^ 2 < 4 * hs κ 1 * (hs κ 0 * (-9) ^ 2 + hs κ 2 * (-9) + hs κ 4) ∧
    hs κ 2 ^ 2 < 4 * hs κ 0 * (hs κ 1 * 9 ^ 2 + hs κ 3 * 9 + hs κ 4) ∧ hs κ 2 ^ 2 < 4 * hs κ 0 * (hs κ 1 * (-9) ^ 2 + hs κ 3 * (-9) + hs κ 4) := by
  decide +kernel

theorem hz_box (κ : Fin 7) (u v : ℤ) (h : Hz κ u v ≤ 0) : -8 ≤ u ∧ u ≤ 8 ∧ -8 ≤ v ∧ v ≤ 8 := by
  by_contra hh
  have h' : u ≤ -9 ∨ 9 ≤ u ∨ v ≤ -9 ∨ 9 ≤ v := by omega
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := tabH κ
  have t0' : (0 : ℝ) < hs κ 0 := by exact_mod_cast t0
  have t1' : (0 : ℝ) < hs κ 1 := by exact_mod_cast t1
  have t2' : (0 : ℝ) ≤ 18 * hs κ 0 + hs κ 2 := by exact_mod_cast t2
  have t3' : -18 * (hs κ 0 : ℝ) + hs κ 2 ≤ 0 := by exact_mod_cast t3
  have t4' : (0 : ℝ) ≤ 18 * hs κ 1 + hs κ 3 := by exact_mod_cast t4
  have t5' : -18 * (hs κ 1 : ℝ) + hs κ 3 ≤ 0 := by exact_mod_cast t5
  have t6' : (hs κ 3 : ℝ) ^ 2 < 4 * hs κ 1 * (hs κ 0 * 9 ^ 2 + hs κ 2 * 9 + hs κ 4) := by exact_mod_cast t6
  have t7' : (hs κ 3 : ℝ) ^ 2 < 4 * hs κ 1 * (hs κ 0 * (-9) ^ 2 + hs κ 2 * (-9) + hs κ 4) := by exact_mod_cast t7
  have t8' : (hs κ 2 : ℝ) ^ 2 < 4 * hs κ 0 * (hs κ 1 * 9 ^ 2 + hs κ 3 * 9 + hs κ 4) := by exact_mod_cast t8
  have t9' : (hs κ 2 : ℝ) ^ 2 < 4 * hs κ 0 * (hs κ 1 * (-9) ^ 2 + hs κ 3 * (-9) + hs κ 4) := by exact_mod_cast t9
  have key : (0 : ℝ) < hs κ 0 * (u : ℝ) ^ 2 + hs κ 1 * (v : ℝ) ^ 2 + hs κ 2 * u + hs κ 3 * v + hs κ 4 := by
    rcases h' with h | h | h | h
    · have h : (u : ℝ) ≤ -9 := by exact_mod_cast h
      refine posx t1' (mul_nonneg_of_nonpos_of_nonpos (by linarith) ?_) t7'
      have := mul_le_mul_of_nonneg_left (by linarith : (u : ℝ) + -9 ≤ -18) t0'.le
      linarith
    · have h : (9 : ℝ) ≤ u := by exact_mod_cast h
      refine posx t1' (mul_nonneg (by linarith) ?_) t6'
      have := mul_le_mul_of_nonneg_left (by linarith : (18 : ℝ) ≤ u + 9) t0'.le
      linarith
    · have h : (v : ℝ) ≤ -9 := by exact_mod_cast h
      have := posx (z := (u : ℝ)) t0' (mul_nonneg_of_nonpos_of_nonpos (a := (v : ℝ) - -9) (b := hs κ 1 * ((v : ℝ) + -9) + hs κ 3) (by linarith) (by
        have := mul_le_mul_of_nonneg_left (by linarith : (v : ℝ) + -9 ≤ -18) t1'.le
        linarith)) t9'
      linarith
    · have h : (9 : ℝ) ≤ v := by exact_mod_cast h
      have := posx (z := (u : ℝ)) t0' (mul_nonneg (a := (v : ℝ) - 9) (b := hs κ 1 * ((v : ℝ) + 9) + hs κ 3) (by linarith) (by
        have := mul_le_mul_of_nonneg_left (by linarith : (18 : ℝ) ≤ v + 9) t1'.le
        linarith)) t8'
      linarith
  have : (0 : ℤ) < Hz κ u v := by unfold Hz; exact_mod_cast key
  omega

theorem tabN : ∀ κ : Fin 7, (κ : ℕ) < 2 → ∀ u v : Fin 17, Hz κ ((u : ℕ) - 8) ((v : ℕ) - 8) < 0 →
    (hb κ 0 ≤ (u : ℕ) - 8 ∧ ((u : ℕ) : ℤ) - 8 ≤ hb κ 1 ∧ hb κ 2 ≤ (v : ℕ) - 8 ∧ ((v : ℕ) : ℤ) - 8 ≤ hb κ 3) ∧
    Hz κ ((u : ℕ) - 8 + 1) ((v : ℕ) - 8) ≤ 0 ∧ Hz κ ((u : ℕ) - 8 - 1) ((v : ℕ) - 8) ≤ 0 ∧ Hz κ ((u : ℕ) - 8) ((v : ℕ) - 8 + 1) ≤ 0 ∧ Hz κ ((u : ℕ) - 8) ((v : ℕ) - 8 - 1) ≤ 0 := by
  decide +kernel

theorem hz_neg (κ : Fin 7) (hκ : (κ : ℕ) < 2) (u v : ℤ) (h : Hz κ u v < 0) : (hb κ 0 ≤ u ∧ u ≤ hb κ 1 ∧ hb κ 2 ≤ v ∧ v ≤ hb κ 3) ∧
    Hz κ (u + 1) v ≤ 0 ∧ Hz κ (u - 1) v ≤ 0 ∧ Hz κ u (v + 1) ≤ 0 ∧ Hz κ u (v - 1) ≤ 0 := by
  obtain ⟨b1, b2, b3, b4⟩ := hz_box κ u v h.le
  obtain ⟨u', hu⟩ : ∃ u' : Fin 17, u = (u' : ℕ) - 8 := ⟨⟨(u + 8).toNat, by omega⟩, by simp only; omega⟩
  obtain ⟨v', hv⟩ : ∃ v' : Fin 17, v = (v' : ℕ) - 8 := ⟨⟨(v + 8).toNat, by omega⟩, by simp only; omega⟩
  subst hu hv
  exact tabN κ hκ u' v' h

theorem shD (i j x z : ℝ) : (eD i j).F x z = 1 / 2 * ((x - i) ^ 2 + 2 * (z - j) ^ 2 - (x - i) - 2) := by simp only [eD, Ell.F]; ring
theorem shD' (i j x z : ℝ) : (eD' i j).F x z = 1 / 2 * (2 * (x - i) ^ 2 + (z - j) ^ 2 - (z - j) - 2) := by simp only [eD', Ell.F]; ring
theorem shX (i j x z : ℝ) : (eX i j).F x z = 1 / 3 * ((x - i) ^ 2 + 3 * (z - j) ^ 2 - 4) := by simp only [eX, Ell.F]; ring
theorem shX' (i j x z : ℝ) : (eX' i j).F x z = 1 / 3 * (3 * (x - i) ^ 2 + (z - j) ^ 2 - 4) := by simp only [eX', Ell.F]; ring
theorem shC (u j x z : ℝ) : (eC (u - 1) u (u + 1) j).F x z = 1 / 2 * (2 * (x - u) ^ 2 + (z - j) ^ 2 - (z - j) - 2) := by
  simp only [eC, Ell.F]
  rw [show u - (u - 1) = 1 by ring, show u + 1 - u = 1 by ring, show u + 1 - (u - 1) = 2 by ring, show (u - 1 + (u + 1)) / 2 = u by ring]; ring

section
variable {N1 M1 : ℕ}

/-- the domino caps -/
def Dom : Ix0 → Prop
  | .rdom _ _ => True
  | .rD _ => True
  | .cdom _ _ => True
  | .cD _ => True
  | _ => False

/-- each host cap has one of the seven shapes, and its hole is inside the grid -/
theorem host_shape (d : {c : Ix0 // c.Ok N1 M1 (∅ : Finset ℝ).card}) : ∃ (κ : Fin 7) (i j : ℤ) (k : ℝ), 0 < k ∧
    (∀ t r : ℕ, (cap0 N1 M1 ∅ d.1).F t r = k * (Hz κ (t - i) (r - j) : ℤ)) ∧
    (1 ≤ i + hb κ 0 ∧ i + hb κ 1 ≤ N1 + 99 ∧ 1 ≤ j + hb κ 2 ∧ j + hb κ 3 ≤ M1 + 99) ∧ ((κ : ℕ) < 4 ∨ d.1 = .L1 ∨ d.1 = .L2 ∨ d.1 = .L3) ∧ (Dom d.1 → (κ : ℕ) < 2) := by
  obtain ⟨c, hc⟩ := d
  cases c with
  | rdom z s =>
    simp only [Ix0.Ok] at hc
    have h1 := PR_spec N1 M1 z
    have h2 := s.isLt
    obtain ⟨I, hI⟩ : ∃ I : ℕ, I = PR N1 M1 z + 1 + 4 * (s : ℕ) + 2 * (z % 2) := ⟨_, rfl⟩
    refine ⟨0, I, z, 1 / 2, by norm_num, fun t r => ?_, ?_, Or.inl (by decide), fun _ => by decide⟩
    · show (eD ((PR N1 M1 z + 1 + 4 * (s : ℕ) + 2 * (z % 2) : ℕ) : ℝ) z).F t r = _
      rw [← hI, shD]; simp only [Hz, hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    · simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  | rD j =>
    simp only [Ix0.Ok] at hc
    have h1 := PR_spec N1 M1 j
    obtain ⟨I, hI⟩ : ∃ I : ℕ, I = PR N1 M1 j + 15 + 3 * (j % 3) := ⟨_, rfl⟩
    refine ⟨1, I, j, 1 / 2, by norm_num, fun t r => ?_, ?_, Or.inl (by decide), fun _ => by decide⟩
    · show (eD' ((PR N1 M1 j + 15 + 3 * (j % 3) : ℕ) : ℝ) j).F t r = _
      rw [← hI, shD']; simp only [Hz, hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    · simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  | rX j =>
    simp only [Ix0.Ok] at hc
    have h1 := PR_spec N1 M1 j
    obtain ⟨I, hI⟩ : ∃ I : ℕ, I = PR N1 M1 j + 24 + 3 * (j % 4) := ⟨_, rfl⟩
    refine ⟨3, I, j, 1 / 3, by norm_num, fun t r => ?_, ?_, Or.inl (by decide), fun h => h.elim⟩
    · show (eX' ((PR N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℝ) j).F t r = _
      rw [← hI, shX']; simp only [Hz, hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    · simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  | cdom u s =>
    simp only [Ix0.Ok, Finset.card_empty, add_zero] at hc
    have h1 := PC_spec (N1 + (∅ : Finset ℝ).card) M1 u
    have h2 := s.isLt
    obtain ⟨I, hI⟩ : ∃ I : ℕ, I = PC (N1 + (∅ : Finset ℝ).card) M1 u + 1 + 4 * (s : ℕ) + 2 * (u % 2) := ⟨_, rfl⟩
    simp only [Finset.card_empty] at h1
    refine ⟨1, u, I, 1 / 2, by norm_num, fun t r => ?_, ?_, Or.inl (by decide), fun _ => by decide⟩
    · show (eC (col N1 ∅ (u - 1)) (col N1 ∅ u) (col N1 ∅ (u + 1)) ((PC (N1 + (∅ : Finset ℝ).card) M1 u + 1 + 4 * (s : ℕ) + 2 * (u % 2) : ℕ) : ℝ)).F t r = _
      have n1 : nn N1 ∅ = N1 + 101 := by simp only [nn, Finset.card_empty, Nat.add_zero]
      rw [← hI, col0 (by omega), col0 (by omega), col0 (by omega), Nat.cast_sub hc.1, Nat.cast_one, Nat.cast_add, Nat.cast_one, shC]
      simp only [Hz, hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    · simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; simp only [Finset.card_empty] at hI; omega
  | cD i =>
    simp only [Ix0.Ok] at hc
    have h1 := PC_spec N1 M1 i
    obtain ⟨I, hI⟩ : ∃ I : ℕ, I = PC N1 M1 i + 15 + 3 * (i % 3) := ⟨_, rfl⟩
    refine ⟨0, i, I, 1 / 2, by norm_num, fun t r => ?_, ?_, Or.inl (by decide), fun _ => by decide⟩
    · show (eD i ((PC N1 M1 i + 15 + 3 * (i % 3) : ℕ) : ℝ)).F t r = _
      rw [← hI, shD]; simp only [Hz, hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    · simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  | cX i =>
    simp only [Ix0.Ok] at hc
    have h1 := PC_spec N1 M1 i
    obtain ⟨I, hI⟩ : ∃ I : ℕ, I = PC N1 M1 i + 24 + 3 * (i % 4) := ⟨_, rfl⟩
    refine ⟨2, i, I, 1 / 3, by norm_num, fun t r => ?_, ?_, Or.inl (by decide), fun h => h.elim⟩
    · show (eX i ((PC N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℝ)).F t r = _
      rw [← hI, shX]; simp only [Hz, hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    · simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  | L1 =>
    refine ⟨4, N1 + 40, M1 + 45, 1, by norm_num, fun t r => ?_, ?_, Or.inr (Or.inl rfl), fun h => h.elim⟩
    · show (⟨15, 1, 64, N1 + 40, M1 + 45⟩ : Ell).F t r = _
      simp only [Ell.F, Hz, hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    · simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  | L2 =>
    refine ⟨5, N1 + 48, M1 + 45, 1, by norm_num, fun t r => ?_, ?_, Or.inr (Or.inr (Or.inl rfl)), fun h => h.elim⟩
    · show (⟨15, 4, 256, N1 + 48, M1 + 45⟩ : Ell).F t r = _
      simp only [Ell.F, Hz, hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    · simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  | L3 =>
    refine ⟨6, N1 + 47, M1 + 56, 1, by norm_num, fun t r => ?_, ?_, Or.inr (Or.inr (Or.inr rfl)), fun h => h.elim⟩
    · show (⟨1, 15, 64, N1 + 47, M1 + 56⟩ : Ell).F t r = _
      simp only [Ell.F, Hz, hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    · simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega

/-! ### The other host caps: boxes, in half units -/

/-- box of the open ellipse of X', X, L1, L2, L3 (y = floor of 2x, w = floor of 2z) -/
def IB (N1 M1 : ℕ) (y w : ℤ) : Ix0 → Prop
  | .rX j => 2 * ((PR N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℤ) - 3 ≤ y ∧ y ≤ 2 * ((PR N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℤ) + 3 - 1 ∧ 2 * (j : ℤ) - 4 ≤ w ∧ w ≤ 2 * (j : ℤ) + 4 - 1
  | .cX i => 2 * (i : ℤ) - 4 ≤ y ∧ y ≤ 2 * (i : ℤ) + 4 - 1 ∧ 2 * ((PC N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℤ) - 3 ≤ w ∧ w ≤ 2 * ((PC N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℤ) + 3 - 1
  | .L1 => 2 * (N1 + 40 : ℤ) - 6 ≤ y ∧ y ≤ 2 * (N1 + 40 : ℤ) + 6 - 1 ∧ 2 * (M1 + 45 : ℤ) - 16 ≤ w ∧ w ≤ 2 * (M1 + 45 : ℤ) + 16 - 1
  | .L2 => 2 * (N1 + 48 : ℤ) - 10 ≤ y ∧ y ≤ 2 * (N1 + 48 : ℤ) + 10 - 1 ∧ 2 * (M1 + 45 : ℤ) - 16 ≤ w ∧ w ≤ 2 * (M1 + 45 : ℤ) + 16 - 1
  | .L3 => 2 * (N1 + 47 : ℤ) - 16 ≤ y ∧ y ≤ 2 * (N1 + 47 : ℤ) + 16 - 1 ∧ 2 * (M1 + 56 : ℤ) - 6 ≤ w ∧ w ≤ 2 * (M1 + 56 : ℤ) + 6 - 1
  | _ => False

theorem fl {x c : ℝ} {k : ℤ} (I : ℤ) (hI : c = I) (hk : 0 ≤ k) (h : (x - c) ^ 2 < ((k : ℝ) / 2) ^ 2) : 2 * I - k ≤ ⌊2 * x⌋ ∧ ⌊2 * x⌋ ≤ 2 * I + k - 1 := by
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq h (by linarith))
  rw [hI] at h1 h2
  constructor
  · rw [Int.le_floor]; push_cast; linarith
  · have : ⌊2 * x⌋ < 2 * I + k := by rw [Int.floor_lt]; push_cast; linarith
    omega

theorem big_box {d : Ix0} (hd : ¬ Dom d) {x z : ℝ} (h : (cap0 N1 M1 ∅ d).F x z < 0) : IB N1 M1 ⌊2 * x⌋ ⌊2 * z⌋ d := by
  cases d with
  | rdom z s => exact absurd trivial hd
  | rD j => exact absurd trivial hd
  | cdom u s => exact absurd trivial hd
  | cD i => exact absurd trivial hd
  | rX j =>
    have h' : (eX' ((PR N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℝ) j).F x z < 0 := h
    rw [shX'] at h'
    have s1 := sq_nonneg (x - ((PR N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℝ))
    have s2 := sq_nonneg (z - (j : ℝ))
    obtain ⟨a1, a2⟩ := fl (k := 3) ((PR N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℤ) (Int.cast_natCast _).symm (by norm_num) (by push_cast at *; linarith : (x - ((PR N1 M1 j + 24 + 3 * (j % 4) : ℕ) : ℝ)) ^ 2 < _)
    obtain ⟨b1, b2⟩ := fl (k := 4) (j : ℤ) (Int.cast_natCast _).symm (by norm_num) (by push_cast at *; linarith : (z - (j : ℝ)) ^ 2 < _)
    exact ⟨a1, a2, b1, b2⟩
  | cX i =>
    have h' : (eX i ((PC N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℝ)).F x z < 0 := h
    rw [shX] at h'
    have s1 := sq_nonneg (x - (i : ℝ))
    have s2 := sq_nonneg (z - ((PC N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℝ))
    obtain ⟨a1, a2⟩ := fl (k := 4) (i : ℤ) (Int.cast_natCast _).symm (by norm_num) (by push_cast at *; linarith : (x - (i : ℝ)) ^ 2 < _)
    obtain ⟨b1, b2⟩ := fl (k := 3) ((PC N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℤ) (Int.cast_natCast _).symm (by norm_num) (by push_cast at *; linarith : (z - ((PC N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℝ)) ^ 2 < _)
    exact ⟨a1, a2, b1, b2⟩
  | L1 =>
    have h' : (15 : ℝ) * (x - (N1 + 40)) ^ 2 + 1 * (z - (M1 + 45)) ^ 2 - 64 < 0 := h
    have s1 := sq_nonneg (x - ((N1 : ℝ) + 40))
    have s2 := sq_nonneg (z - ((M1 : ℝ) + 45))
    obtain ⟨a1, a2⟩ := fl (k := 6) (N1 + 40 : ℤ) (by push_cast; rfl) (by norm_num) (by push_cast; linarith : (x - ((N1 : ℝ) + 40)) ^ 2 < _)
    obtain ⟨b1, b2⟩ := fl (k := 16) (M1 + 45 : ℤ) (by push_cast; rfl) (by norm_num) (by push_cast; linarith : (z - ((M1 : ℝ) + 45)) ^ 2 < _)
    exact ⟨a1, a2, b1, b2⟩
  | L2 =>
    have h' : (15 : ℝ) * (x - (N1 + 48)) ^ 2 + 4 * (z - (M1 + 45)) ^ 2 - 256 < 0 := h
    have s1 := sq_nonneg (x - ((N1 : ℝ) + 48))
    have s2 := sq_nonneg (z - ((M1 : ℝ) + 45))
    obtain ⟨a1, a2⟩ := fl (k := 10) (N1 + 48 : ℤ) (by push_cast; rfl) (by norm_num) (by push_cast; linarith : (x - ((N1 : ℝ) + 48)) ^ 2 < _)
    obtain ⟨b1, b2⟩ := fl (k := 16) (M1 + 45 : ℤ) (by push_cast; rfl) (by norm_num) (by push_cast; linarith : (z - ((M1 : ℝ) + 45)) ^ 2 < _)
    exact ⟨a1, a2, b1, b2⟩
  | L3 =>
    have h' : (1 : ℝ) * (x - (N1 + 47)) ^ 2 + 15 * (z - (M1 + 56)) ^ 2 - 64 < 0 := h
    have s1 := sq_nonneg (x - ((N1 : ℝ) + 47))
    have s2 := sq_nonneg (z - ((M1 : ℝ) + 56))
    obtain ⟨a1, a2⟩ := fl (k := 16) (N1 + 47 : ℤ) (by push_cast; rfl) (by norm_num) (by push_cast; linarith : (x - ((N1 : ℝ) + 47)) ^ 2 < _)
    obtain ⟨b1, b2⟩ := fl (k := 6) (M1 + 56 : ℤ) (by push_cast; rfl) (by norm_num) (by push_cast; linarith : (z - ((M1 : ℝ) + 56)) ^ 2 < _)
    exact ⟨a1, a2, b1, b2⟩

theorem ib_out {y w : ℤ} {d : Ix0} (h : IB N1 M1 y w d) : 2 * (N1 : ℤ) ≤ y ∨ 2 * (M1 : ℤ) ≤ w := by
  cases d <;> simp only [IB] at h
  case rX j => have := PR_spec N1 M1 j; omega
  case cX i => have := PC_spec N1 M1 i; omega
  all_goals omega

theorem ib_sep {y w : ℤ} {d d' : Ix0} (h : IB N1 M1 y w d) (h' : IB N1 M1 y w d') : d = d' := by
  cases d <;> simp only [IB] at h <;> cases d' <;> simp only [IB] at h'
  case rX.rX j i => have := PR_spec N1 M1 j; have := PR_spec N1 M1 i; congr 1; omega
  case rX.cX j i => have := PR_spec N1 M1 j; have := PC_spec N1 M1 i; exfalso; omega
  case rX.L1 j => have := PR_spec N1 M1 j; exfalso; omega
  case rX.L2 j => have := PR_spec N1 M1 j; exfalso; omega
  case rX.L3 j => have := PR_spec N1 M1 j; exfalso; omega
  case cX.rX j i => have := PC_spec N1 M1 j; have := PR_spec N1 M1 i; exfalso; omega
  case cX.cX j i => have := PC_spec N1 M1 j; have := PC_spec N1 M1 i; congr 1; omega
  case cX.L1 j => have := PC_spec N1 M1 j; exfalso; omega
  case cX.L2 j => have := PC_spec N1 M1 j; exfalso; omega
  case cX.L3 j => have := PC_spec N1 M1 j; exfalso; omega
  case L1.rX j => have := PR_spec N1 M1 j; exfalso; omega
  case L2.rX j => have := PR_spec N1 M1 j; exfalso; omega
  case L3.rX j => have := PR_spec N1 M1 j; exfalso; omega
  case L1.cX j => have := PC_spec N1 M1 j; exfalso; omega
  case L2.cX j => have := PC_spec N1 M1 j; exfalso; omega
  case L3.cX j => have := PC_spec N1 M1 j; exfalso; omega
  all_goals first | rfl | (exfalso; omega)

/-! ### Dominoes -/

/-- no strict sign change on a grid edge -/
theorem host_N (d : {c : Ix0 // c.Ok N1 M1 (∅ : Finset ℝ).card}) (hd : Dom d.1) :
    (∀ a b r : ℕ, Adj (nn N1 ∅) a b → ¬ (cap0 N1 M1 ∅ d.1).F a r * (cap0 N1 M1 ∅ d.1).F b r < 0) ∧
    ∀ a b t : ℕ, Adj (mm M1) a b → ¬ (cap0 N1 M1 ∅ d.1).F t a * (cap0 N1 M1 ∅ d.1).F t b < 0 := by
  obtain ⟨κ, i, j, k, k0, hF, ⟨B1, B2, B3, B4⟩, -, hκ⟩ := host_shape d
  replace hκ := hκ hd
  have n1 : nn N1 ∅ = N1 + 101 := by simp only [nn, Finset.card_empty, Nat.add_zero]
  have neg : ∀ t r : ℕ, (cap0 N1 M1 ∅ d.1).F t r < 0 → Hz κ (t - i) (r - j) < 0 := by
    intro t r h
    rw [hF] at h
    by_contra q
    have : (0 : ℝ) ≤ (Hz κ (t - i) (r - j) : ℤ) := by exact_mod_cast not_lt.1 q
    have := mul_nonneg k0.le this
    linarith
  have pos : ∀ t r : ℕ, 0 < (cap0 N1 M1 ∅ d.1).F t r → 0 < Hz κ (t - i) (r - j) := by
    intro t r h
    rw [hF] at h
    exact_mod_cast (mul_pos_iff_of_pos_left k0).1 h
  constructor
  · intro a b r hab h
    rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have p := pos _ _ h1
      obtain ⟨⟨c1, c2, -, -⟩, -, q, -, -⟩ := hz_neg κ hκ _ _ (neg _ _ h2)
      rcases hab with ⟨rfl, -⟩ | ⟨rfl, hb⟩
      · rw [show (((a + 1 : ℕ) : ℤ) - i - 1) = a - i by push_cast; ring] at q; omega
      · omega
    · have p := pos _ _ h2
      obtain ⟨⟨c1, c2, -, -⟩, q, -, -, -⟩ := hz_neg κ hκ _ _ (neg _ _ h1)
      rcases hab with ⟨rfl, -⟩ | ⟨rfl, hb⟩
      · rw [show ((a : ℤ) - i + 1) = ((a + 1 : ℕ) : ℤ) - i by push_cast; ring] at q; omega
      · push_cast at c1; omega
  · intro a b t hab h
    rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have p := pos _ _ h1
      obtain ⟨⟨-, -, c1, c2⟩, -, -, -, q⟩ := hz_neg κ hκ _ _ (neg _ _ h2)
      rcases hab with ⟨rfl, -⟩ | ⟨rfl, hb⟩
      · rw [show (((a + 1 : ℕ) : ℤ) - j - 1) = a - j by push_cast; ring] at q; omega
      · simp only [mm] at hb; omega
    · have p := pos _ _ h2
      obtain ⟨⟨-, -, c1, c2⟩, -, -, q, -⟩ := hz_neg κ hκ _ _ (neg _ _ h1)
      rcases hab with ⟨rfl, -⟩ | ⟨rfl, hb⟩
      · rw [show ((a : ℤ) - j + 1) = ((a + 1 : ℕ) : ℤ) - j by push_cast; ring] at q; omega
      · push_cast at c1; omega

variable {ι : Type} {C : ι → Ell} {K : ι → Prop}

/-- a face that contains a domino cap is contained in a valid cell -/
theorem host_facet [Finite ι] (hA : Sys N1 M1 ∅ C K) {Z : Set (Vtx ι N1 M1 ∅)} {p q : ℝ × ℝ} (hp : PP (nn N1 ∅) p) (hq : PP (mm M1) q)
    (hx : ∀ v, 0 ≤ T p q (vec N1 M1 ∅ C v) ∧ (T p q (vec N1 M1 ∅ C v) = 0 ↔ v ∈ Z)) (d : {c : Ix0 // c.Ok N1 M1 (∅ : Finset ℝ).card}) (hD : Dom d.1) (hd : .inr (.inr (.inr d)) ∈ Z) :
    ∃ t r, ok N1 M1 ∅ C t r ∧ Z ⊆ {v | Inc N1 M1 ∅ C t r v} := by
  classical
  have := Fintype.ofFinite (Vtx ι N1 M1 ∅)
  obtain ⟨n1, n2⟩ := host_N d hD
  have e0 : vec N1 M1 ∅ C (.inr (.inr (.inr d))) = (cap0 N1 M1 ∅ d.1).vec := rfl
  obtain ⟨t, r, ht, hr, h1, h2⟩ := rimmin (n := nn N1 ∅) (m := mm M1) (by simp only [nn]; omega) (by simp only [mm]; omega) (cap0 N1 M1 ∅ d.1).vec (∑ v ∈ Finset.univ.filter (· ∈ Z), vec N1 M1 ∅ C v)
    (fun a b r hab _ => by rw [T_vec, T_vec]; exact n1 a b r hab) (fun a b t hab _ => by rw [T_vec, T_vec]; exact n2 a b t hab) hp hq (by rw [← e0]; exact (hx _).2.2 hd)
  have vt : ((t : ℕ) : ZMod (nn N1 ∅)).val = t := ZMod.val_natCast_of_lt ht
  have vr : ((r : ℕ) : ZMod (mm M1)).val = r := ZMod.val_natCast_of_lt hr
  have o : ok N1 M1 ∅ C (t : ZMod (nn N1 ∅)) (r : ZMod (mm M1)) := by
    refine rim_ok hA (.inr d) _ _ ?_
    show (cap0 N1 M1 ∅ d.1).F (col N1 ∅ _) _ = 0
    rw [vt, vr, col0 ht, ← T_vec]; exact h1
  refine ⟨_, _, o, fun v hv => ?_⟩
  have TS : ∀ p' q' : ℝ × ℝ, T p' q' (∑ v ∈ Finset.univ.filter (· ∈ Z), vec N1 M1 ∅ C v) = ∑ v ∈ Finset.univ.filter (· ∈ Z), T p' q' (vec N1 M1 ∅ C v) := fun p' q' => map_sum (TL p' q') _ _
  have e1 : ∀ v, TT N1 M1 ∅ (t : ZMod (nn N1 ∅)) (r : ZMod (mm M1)) (vec N1 M1 ∅ C v) = T (pt t) (pt r) (vec N1 M1 ∅ C v) := by
    intro v; unfold TT; rw [vt, vr, col0 ht]
  rw [TS, TS, Finset.sum_eq_zero (s := Finset.univ.filter (· ∈ Z)) (f := fun v => T p q (vec N1 M1 ∅ C v)) (fun v hv => (hx v).2.2 (Finset.mem_filter.1 hv).2)] at h2
  have nn0 : ∀ v ∈ Finset.univ.filter (· ∈ Z), 0 ≤ T (pt t) (pt r) (vec N1 M1 ∅ C v) := fun v _ => by rw [← e1]; exact (form_val hA o v).1
  have := (Finset.sum_eq_zero_iff_of_nonneg nn0).1 (le_antisymm h2 (Finset.sum_nonneg nn0)) v (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
  rw [← e1] at this
  exact (form_val hA o v).2.1 this

end

/-! ## 2. The gadget caps -/

theorem mk_T (κ : Fin 6) (x0 z0 : ℝ) (p q : ℝ × ℝ) : T p q (mk κ x0 z0).vec = Pr κ (p.1 - x0) (q.1 - z0) + co κ 0 * (p.2 - p.1 ^ 2) + co κ 1 * (q.2 - q.1 ^ 2) := by
  rw [mk_vec]; simp only [T, Pr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- weights: each row is 0 outside one pair or one triple of caps that have no common point -/
def wv : Fin 10 → Fin 6 → ℤ := ![![1, 0, 1, 0, 0, 0], ![1, 0, 0, 3, 0, 0], ![4, 0, 0, 0, 1, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0], ![0, 2, 0, 0, 1, 0],
  ![0, 0, 1, 1, 0, 0], ![0, 0, 2, 0, 0, 1], ![0, 0, 0, 3, 0, 1], ![1, 1, 0, 0, 0, 1]]
def cw (m : Fin 10) (j : Fin 5) : ℤ := wv m 0 * co 0 j + wv m 1 * co 1 j + wv m 2 * co 2 j + wv m 3 * co 3 j + wv m 4 * co 4 j + wv m 5 * co 5 j

theorem tabW : ∀ m, 0 < cw m 0 ∧ 0 < cw m 1 ∧ cw m 1 * cw m 2 ^ 2 + cw m 0 * cw m 3 ^ 2 < 4 * cw m 0 * cw m 1 * cw m 4 := by decide +kernel

theorem posW (m : Fin 10) (x z : ℝ) : 0 < ∑ κ, (wv m κ : ℝ) * Pr κ x z := by
  obtain ⟨h0, h1, h2⟩ := tabW m
  have h0' : (0 : ℝ) < cw m 0 := by exact_mod_cast h0
  have h1' : (0 : ℝ) < cw m 1 := by exact_mod_cast h1
  have h2' : (cw m 1 : ℝ) * cw m 2 ^ 2 + cw m 0 * cw m 3 ^ 2 < 4 * cw m 0 * cw m 1 * cw m 4 := by exact_mod_cast h2
  have e : ∑ κ, (wv m κ : ℝ) * Pr κ x z = cw m 0 * x ^ 2 + cw m 1 * z ^ 2 + cw m 2 * x + cw m 3 * z + cw m 4 := by
    simp only [Fin.sum_univ_six, Pr, cw]; push_cast; ring
  rw [e]
  have h3 : 0 < 4 * (cw m 0 : ℝ) * cw m 1 := by positivity
  refine (mul_pos_iff_of_pos_left h3).1 ?_
  have : 4 * (cw m 0 : ℝ) * cw m 1 * (cw m 0 * x ^ 2 + cw m 1 * z ^ 2 + cw m 2 * x + cw m 3 * z + cw m 4) = cw m 1 * (2 * cw m 0 * x + cw m 2) ^ 2 + cw m 0 * (2 * cw m 1 * z + cw m 3) ^ 2 +
      (4 * cw m 0 * cw m 1 * cw m 4 - (cw m 1 * cw m 2 ^ 2 + cw m 0 * cw m 3 ^ 2)) := by ring
  rw [this]
  have := mul_nonneg h1'.le (sq_nonneg (2 * (cw m 0 : ℝ) * x + cw m 2))
  have := mul_nonneg h0'.le (sq_nonneg (2 * (cw m 1 : ℝ) * z + cw m 3))
  linarith

theorem tabT : ∀ κ₁ κ₂ κ₃ : Fin 6, κ₁ ≠ κ₂ → κ₁ ≠ κ₃ → κ₂ ≠ κ₃ → ∃ m : Fin 10, ∀ κ, 0 ≤ wv m κ ∧ (wv m κ = 0 ∨ κ = κ₁ ∨ κ = κ₂ ∨ κ = κ₃) := by decide +kernel

/-- no three gadget caps have a common point -/
theorem no3 {x z : ℝ} {κ₁ κ₂ κ₃ : Fin 6} (h12 : κ₁ ≠ κ₂) (h13 : κ₁ ≠ κ₃) (h23 : κ₂ ≠ κ₃) (h1 : Pr κ₁ x z ≤ 0) (h2 : Pr κ₂ x z ≤ 0) (h3 : Pr κ₃ x z ≤ 0) : False := by
  obtain ⟨m, hm⟩ := tabT κ₁ κ₂ κ₃ h12 h13 h23
  refine absurd (posW m x z) (not_lt.2 (Finset.sum_nonpos fun κ _ => ?_))
  obtain ⟨w0, w1⟩ := hm κ
  have w0' : (0 : ℝ) ≤ wv m κ := by exact_mod_cast w0
  rcases w1 with w | rfl | rfl | rfl
  · rw [w]; simp
  · exact mul_nonpos_of_nonneg_of_nonpos w0' h1
  · exact mul_nonpos_of_nonneg_of_nonpos w0' h2
  · exact mul_nonpos_of_nonneg_of_nonpos w0' h3

/-- two gadget caps with the same zero inside a grid edge in a row: one of the seven special points -/
theorem tabE : ∀ κ κ' : Fin 6, κ ≠ κ' → ∀ u : Fin 17, ∀ v : Fin 14, Pz κ ((u : ℕ) - 11) ((v : ℕ) - 5) * Pz κ ((u : ℕ) - 11 + 1) ((v : ℕ) - 5) < 0 →
    Pz κ ((u : ℕ) - 11) ((v : ℕ) - 5) * Pz κ' ((u : ℕ) - 11 + 1) ((v : ℕ) - 5) = Pz κ ((u : ℕ) - 11 + 1) ((v : ℕ) - 5) * Pz κ' ((u : ℕ) - 11) ((v : ℕ) - 5) →
    ∃ m : Fin 7, ((sk m : ℕ) : ℤ) - 2 = (u : ℕ) - 11 ∧ ((sr m : ℕ) : ℤ) = (v : ℕ) - 5 ∧ (κ = s1 m ∨ κ = s2 m) := by decide +kernel

/-- none in a column -/
theorem tabF : ∀ κ κ' : Fin 6, κ ≠ κ' → ∀ u : Fin 16, ∀ v : Fin 15, Pz κ ((u : ℕ) - 10) ((v : ℕ) - 6) * Pz κ ((u : ℕ) - 10) ((v : ℕ) - 6 + 1) < 0 →
    Pz κ' ((u : ℕ) - 10) ((v : ℕ) - 6) * Pz κ' ((u : ℕ) - 10) ((v : ℕ) - 6 + 1) < 0 →
    Pz κ ((u : ℕ) - 10) ((v : ℕ) - 6) * Pz κ' ((u : ℕ) - 10) ((v : ℕ) - 6 + 1) ≠ Pz κ ((u : ℕ) - 10) ((v : ℕ) - 6 + 1) * Pz κ' ((u : ℕ) - 10) ((v : ℕ) - 6) := by decide +kernel

/-- no two neighbouring rim cells -/
theorem tabZ : ∀ κ : Fin 6, ∀ u : Fin 16, ∀ v : Fin 14, Pz κ ((u : ℕ) - 10) ((v : ℕ) - 5) = 0 → Pz κ ((u : ℕ) - 10 + 1) ((v : ℕ) - 5) ≠ 0 ∧ Pz κ ((u : ℕ) - 10) ((v : ℕ) - 5 + 1) ≠ 0 := by decide +kernel

end PT4.Acn

#print axioms PT4.Acn.host_facet
#print axioms PT4.Acn.no3
