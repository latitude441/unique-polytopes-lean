/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridLayout.Polygon
public import Library.Classes.Uniqueness
public import Library.Classes.Host
public import Library.Universal.Down

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem 10.2 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" (theorem completion_printed); g1, g2, g3, g4 are the parts of Lemma 10.3(b) for arithmetic systems.

Objects. An arithmetic system (System) consists of N1, M1 >= 1, a finite set Y of real numbers y with 0 < y < N1 that are not integers, and a finite set C1 of caps la (x - c)^2 + mu (z - d)^2 - rho with la, mu, rho > 0. The columns are 0, ..., N1 + 100 and the numbers of Y, in increasing order (col), and the rows are 0, ..., M1 + 100. The conditions are (A1) each cap of C1 is positive at (x, z) if x >= N1 or z >= M1; (A2) the hole of each cap of C1 contains a cell, the holes of different caps of C1 have no common cell, and no rim cell of a cap of C1 is in the hole of a cap of C1; (A3) each cap of C1 is rigid: each function e0 + e1 x + e2 x^2 + e3 z + e4 z^2 that is 0 on its rim cells is a multiple of it; (A4) if points alpha_x in R^2, x a column, are the vertices of a convex polygon in the order of the columns, if alpha_k = (k, k^2) for the integers k = 0, ..., N1 + 100, and if for each cap w in C1 there are an affine function f and a polynomial g of degree at most 2 with f(alpha_x) + g(z) = 0 at all rim cells of w and not 0 at some cell, then alpha_y = (y, y^2) for y in Y. A cell is open if no cap of C is negative there. The conditions (G1) to (G4) and the polytope P(C) (IsP) are those of Section 8 of the paper.

Projective maps. face_form: a set Z of indices is a face of the points v_i in R^d if and only if it is the zero set of a linear form phi on R x R^d that is >= 0 at all (1, v_i); the coefficients of the affine function and of the form are the same numbers. A projective isomorphism from v to w along a bijection sigma is a linear bijection g of R x R^d with g(1, v_i) = k_i (1, w_(sigma i)), k_i > 0. The inverse map and the composition of two such maps are of this kind (proj_symm, proj_trans). Such a map carries faces to faces in both directions, because phi o g^(-1) has the same signs and zeros (proj_comb). Isomorphisms of face lattices can be composed (comb_trans). So projective uniqueness goes over to projective images (pu_transfer). Two families that are both P(C) with the same names are projectively equivalent, name by name: both are images of the same functions under linear bijections, up to positive factors, and a function determines its coefficients (ev_inj, isP_proj).

Setting up. box: a cap of C1 with a value <= 0 at (y, r) has y < N1 and r < M1, by (A1). sys0: the conditions (A1), (A2), (A3) give the conditions of the general construction (Sys0); for the holes and rims only cells with x < N1 and z < M1 matter. C0 is the finite set of the service caps and the level caps of the general construction (mem_C0), and C is the union of C0 and C1 (mem_CC). By (A1), (A2) and the layout of C0 different names of caps give different, not proportional caps (kapEquiv). The lemmas opn_iff, rim_iff, TT_ev, ev_vec say that open cells, rims, values and functions are the same in the printed notation and in the notation of the general construction.

(G1), g1. Each hole contains a cell (hole_cell): for C1 by (A2), for C0 by the layout. Two different caps have no common hole cell and rim cells are open, by the layout facts disj and rim_ok.
(G2), g2. In each row, for any two given columns there is an open cell in another column (layout fact row). Applying this three times gives three different open cells, and they can be ordered (three_sorted). The columns are the same.
(G3), g3. far_of: two numbers a, b with a + 1, b + 1 < n that are different and not neighbours as integers are different and not neighbours modulo n. Each row z with 1 <= z <= M1 + 99 has three domino caps, whose places are p + 1 + 4k + 2 (z mod 2), k = 0, 1, 2, with a margin position p. The places have distance 4 or 8. The four cells in the two columns of the place and the rows z - 1, z + 1 are open rim cells of the domino cap (dom_row). The columns are the same with dom_col.
(G4), g4. Fix an open cell p and call an open cell reached if it is joined to p by a chain of open cells in which consecutive cells are in one row or in one column. If one open cell of a column is reached, all open cells of the column are, and the same holds for rows. So the function 'the column t contains a reached cell' and the function 'the row r contains a reached cell' agree at each open cell. The layout fact conn says that two such functions are constant. The column of p contains a reached cell, so each column does. So each open cell q is reached.

rigid0. The caps of C0 have positive la and mu, and rho > 0 because they are negative at some cell. By the layout fact ker each function that is 0 on the rim of such a cap is a multiple of it.

isP. The general construction (exist) gives a polytope pol whose vertices are images of the functions with positive factors, and in which the zeros at an open cell form a face. With the printed names this is the family pp. The face of an open cell is a facet: it is not the set of all names, because some v is not 0 in the column t (v_off). And it is maximal (cell_max): let a form be >= 0 at all vertices and 0 at the vertices of the cell (t, r). Written as a linear form chi on the functions with the coefficients c0, ..., c4, it is 0 at the two functions v that are 0 in the column t. These are multiples of (y - x_t)(y - q) and (y - x_t)(y - q') with q different from q' (two_v). So c1 = x_t c0 and c2 = x_t^2 c0 (coeffs), and in the same way c3 = z_r c0, c4 = z_r^2 c0. So chi is c0 times the value at (x_t, z_r). If c0 = 0, the face is everything; if not, it is the face of the cell.

pol_unique. Let w be a polytope with an isomorphism of the face lattice from pol to w. The general reduction (first) gives points a_t, one for each column, that are the vertices of a convex polygon, with a_t = (k, k^2) at the integer columns k, and for each cap of C1 functions f, g with f(a_t) + g(r) >= 0 at the open cells and zeros exactly in the rim. Let alpha be the function of the column value with alpha(col t) = a_t. It satisfies the hypotheses of (A4): the polygon condition is polygon_of_Poly; the integer points are given; the functions f, g are 0 on the rim cells of the cap, which are open, and not 0 at some open cell outside the rim (layout fact off). So (A4) gives a_t = (y, y^2) at the columns y in Y too. So all columns have the standard points, and the general lemma finish gives a projective map that induces the isomorphism.

completion_printed. Take C0 and C as above. The caps of C0 are rigid by rigid0, (G1) to (G4) are g1 to g4, and P(C) exists by isP. Let p be any family that is P(C). By isP_proj it is a projective image of pol, so it is projectively unique by pu_transfer. Let L be a subfield of R. If some polytope w with coordinates in L is combinatorially equivalent to p, then the equivalence is induced by a projective map from pol to w, and the general lemma down0 gives y in L for all y in Y. Conversely, if Y is contained in L, the construction gives a realization with all coordinates in L (coord), and it is projectively, hence combinatorially, equivalent to p.

=== STATEMENTS
* face_form : Let v be a family of points of R^d over any index set V and Z a subset of V. Z is the index set of a face of v (there is an affine function that is >= 0 at all v_i and 0 exactly for i in Z) if and only if there is a linear form phi on R x R^d with phi(1, v_i) >= 0 for all i and Z = {i : phi(1, v_i) = 0}.
  Reader verdict: FAITHFUL
* proj_symm : Let v, w be families of points of R^d over V and W and sigma a bijection from V to W. If a projective map carries v to w along sigma (a linear bijection g of R x R^d and numbers k_i > 0 with g(1, v_i) = k_i (1, w_(sigma i)) for all i), then a projective map carries w to v along the inverse of sigma.
  Reader verdict: FAITHFUL
* proj_trans : Let v, w, u be families of points of R^d over V, W, U, sigma a bijection from V to W and tau a bijection from W to U. If a projective map carries v to w along sigma and a projective map carries w to u along tau, then a projective map carries v to u along the composition tau after sigma.
  Reader verdict: FAITHFUL
* comb_trans : Let v, w, u be families of points of R^d over V, W, U, sigma a bijection from V to W and tau a bijection from W to U. If sigma is an isomorphism of the face lattices of v and w (Z is a face of v if and only if sigma(Z) is a face of w, for all Z) and tau one of w and u, then tau after sigma is one of v and u.
  Reader verdict: FAITHFUL
* box : Let (N1, M1, Y, C1) be an arithmetic system, w in C1, y a real number and r a natural number with w(y, r) <= 0. Then y < N1 and r < M1.
  Reader verdict: FAITHFUL
* mem_C0 : A quadratic function w is in the finite set C0(N1, M1, Y) if and only if w = cap0(c) for an index c of the service and level caps that is admissible for N1, M1 and the number of the elements of Y.
  Reader verdict: FAITHFUL
* g1 : Let (N1, M1, Y, C1) be an arithmetic system and C the union of C0(N1, M1, Y) and C1, with the columns 0, ..., N1 + 100 and Y and the rows 0, ..., M1 + 100. Then each cap of C is negative at some cell; two different caps of C are not both negative at any cell; and at each cell where a cap of C is 0 no cap of C is negative.
  Reader verdict: FAITHFUL
* g2 : For an arithmetic system and C = C0 with C1 as in g1: each row contains open cells in three columns t1 < t2 < t3, and each column contains open cells in three rows r1 < r2 < r3. A cell is open if no cap of C is negative there.
  Reader verdict: FAITHFUL
* far_of : Let a, b, n be natural numbers with a + 1 < n, b + 1 < n, a not b, a + 1 not b and b + 1 not a. Then a is not b, (a + 1) mod n is not b, and (b + 1) mod n is not a.
  Reader verdict: FAITHFUL
* g3 : For an arithmetic system and C = C0 with C1 as in g1, let n and m be the numbers of the columns and of the rows; columns are named by their numbers 0, ..., n - 1. For each row r with 1 <= r and r + 2 <= m there are three column numbers i_1, i_2, i_3 with i_k + 2 <= n, pairwise different and not neighbours modulo n, such that for each k there is a cap w in C with: the four cells with column number i_k or i_k + 1 and row r - 1 or r + 1 are open and w is 0 there. For each column number t with 1 <= t and t + 2 <= n there are three rows j_1, j_2, j_3 with j_k + 2 <= m, pairwise different and not neighbours modulo m, such that for each k there is a cap w in C that is 0 at the four cells with column number t - 1 or t + 1 and row j_k or j_k + 1, and these cells are open.
  Reader verdict: FAITHFUL
* g4 : For an arithmetic system and C = C0 with C1 as in g1: for any two open cells p and q there is a finite chain of open cells from p to q in which two consecutive cells are in the same column or in the same row.
  Reader verdict: FAITHFUL
* completion_printed : Let (N1, M1, Y, C1) be an arithmetic system. Then there are finite sets C0 and C of quadratic functions la (x-c)^2 + mu (z-d)^2 - rho such that C is the union of C0 and C1; each w in C0 is a cap (la, mu, rho > 0) and is rigid; C satisfies (G1), (G2), (G3) and (G4) for the columns {0, ..., N1 + 100} with Y and the rows 0, ..., M1 + 100; there is a family p of points of R^4 that is P(C) (IsP: p is the vertex list of a 4-dimensional polytope over the names v_t, u_r, w in C, a linear bijection maps the function of each name to a positive multiple of (1, p of the name), and at each open cell the names whose function is 0 there form a facet, that is, a maximal proper face); and every family p that is P(C) is projectively unique, and for every subfield L of R there is a polytope in R^4 with all vertex coordinates in L that is combinatorially equivalent to p if and only if every element of Y is in L.
  Reader verdict: FAITHFUL
-/

open Module PT4.Red

namespace PT4.PapLay

open PT4.Arith (Ell pt nn mm col colSet Kap Vtx cap cap0 vec pol ok rim Inc Ix0 TT hgt Cols Layout Exist)
open PT4.Cls (Sys0 layout0 exist)

/-! ## 1. Projective maps and face lattices -/

section proj
variable {V W U : Type} {d : ℕ} {v : V → Fin d → ℝ} {w : W → Fin d → ℝ} {u : U → Fin d → ℝ}

theorem face_form (Z : Set V) : PU6.IsFace v Z ↔ ∃ φ : Dual ℝ (ℝ × (Fin d → ℝ)), (∀ i, 0 ≤ φ (1, v i)) ∧ Z = {i | φ (1, v i) = 0} := by
  constructor
  · rintro ⟨b, a, h1, h2⟩
    let φ : Dual ℝ (ℝ × (Fin d → ℝ)) :=
      { toFun := fun y => b * y.1 + ∑ k, a k * y.2 k
        map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
        map_smul' := by
          intro c x
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun k _ => by ring }
    have e : ∀ i, φ (1, v i) = b + ∑ k, a k * v i k := fun i => by show b * 1 + _ = _; rw [mul_one]
    exact ⟨φ, fun i => by rw [e]; exact h1 i, by rw [h2]; ext i; simp only [Set.mem_ofPred_eq, e]⟩
  · rintro ⟨φ, h1, h2⟩
    have e : ∀ i, φ (1, v i) = φ (1, 0) + ∑ k, φ (0, Pi.single k 1) * v i k := by
      intro i
      have : ((1, v i) : ℝ × (Fin d → ℝ)) = (1, 0) + ∑ k, v i k • ((0, Pi.single k 1) : ℝ × (Fin d → ℝ)) := by
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum]
        · ext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [this]
      simp only [map_add, map_sum, map_smul, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    exact ⟨φ (1, 0), fun k => φ (0, Pi.single k 1), fun i => by rw [← e]; exact h1 i, by rw [h2]; ext i; simp only [Set.mem_ofPred_eq, e]⟩

theorem proj_symm {σ : V ≃ W} (h : PU6.IsProjIso v w σ) : PU6.IsProjIso w v σ.symm := by
  obtain ⟨g, k, hk⟩ := h
  refine ⟨g.symm, fun i => (k (σ.symm i))⁻¹, fun i => ⟨inv_pos.2 (hk _).1, ?_⟩⟩
  have e := (hk (σ.symm i)).2
  rw [Equiv.apply_symm_apply] at e
  rw [LinearEquiv.symm_apply_eq, map_smul, e, smul_smul, inv_mul_cancel₀ (hk _).1.ne', one_smul]

theorem proj_trans {σ : V ≃ W} {τ : W ≃ U} (h : PU6.IsProjIso v w σ) (h' : PU6.IsProjIso w u τ) : PU6.IsProjIso v u (σ.trans τ) := by
  obtain ⟨g, k, hk⟩ := h
  obtain ⟨g', k', hk'⟩ := h'
  refine ⟨g.trans g', fun i => k i * k' (σ i), fun i => ⟨mul_pos (hk i).1 (hk' _).1, ?_⟩⟩
  rw [LinearEquiv.trans_apply, (hk i).2, map_smul, (hk' _).2, smul_smul]; rfl

/-- a projective map is an isomorphism of the face lattices -/
theorem proj_comb {σ : V ≃ W} (h : PU6.IsProjIso v w σ) : PU6.IsCombIso v w σ := by
  have key : ∀ {V W : Type} {v : V → Fin d → ℝ} {w : W → Fin d → ℝ} {σ : V ≃ W}, PU6.IsProjIso v w σ → ∀ Z : Set V, PU6.IsFace v Z → PU6.IsFace w (σ '' Z) := by
    intro V W v w σ h Z hZ
    obtain ⟨g, k, hk⟩ := proj_symm h
    obtain ⟨φ, h1, h2⟩ := (face_form Z).1 hZ
    refine (face_form _).2 ⟨φ ∘ₗ g.toLinearMap, fun i => ?_, ?_⟩
    · show 0 ≤ φ (g (1, w i))
      rw [(hk i).2, map_smul]; exact mul_nonneg (hk i).1.le (h1 _)
    · ext i
      show _ ↔ φ (g (1, w i)) = 0
      rw [(hk i).2, map_smul, smul_eq_mul, mul_eq_zero, h2]
      constructor
      · rintro ⟨j, hj, rfl⟩; right; simpa using hj
      · rintro (h | h)
        · exact absurd h (hk i).1.ne'
        · exact ⟨σ.symm i, h, by simp⟩
  intro Z
  refine ⟨key h Z, fun hZ => ?_⟩
  have := key (proj_symm h) _ hZ
  rwa [← Set.image_comp, Equiv.symm_comp_self, Set.image_id] at this

theorem comb_trans {σ : V ≃ W} {τ : W ≃ U} (h : PU6.IsCombIso v w σ) (h' : PU6.IsCombIso w u τ) : PU6.IsCombIso v u (σ.trans τ) := by
  intro Z
  rw [h Z, h' _, ← Set.image_comp]; rfl

/-- projective uniqueness goes over to each projective image, with other names -/
theorem pu_transfer {σ : V ≃ W} (h : PU6.IsProjIso v w σ) (hv : PU6.ProjectivelyUnique v) : PU6.ProjectivelyUnique w := by
  intro κ _ q hq τ hτ
  have := hv κ q hq (σ.trans τ) (comb_trans (proj_comb h) hτ)
  have e := proj_trans (proj_symm h) this
  have : σ.symm.trans (σ.trans τ) = τ := by ext i; simp
  rwa [this] at e

end proj

/-- the function determines its five coefficients -/
theorem ev_inj {e e' : Fin 5 → ℝ} (h : ∀ y s, ev e y s = ev e' y s) : e = e' := by
  have k0 := h 0 0
  have k1 := h 1 0
  have k2 := h (-1) 0
  have k3 := h 0 1
  have k4 := h 0 (-1)
  simp only [ev] at k0 k1 k2 k3 k4
  funext i
  fin_cases i
  · show e 0 = e' 0; linarith
  · show e 1 = e' 1; linarith
  · show e 2 = e' 2; linarith
  · show e 3 = e' 3; linarith
  · show e 4 = e' 4; linarith

/-- two polytopes that are P(C) are projectively equivalent, name by name -/
theorem isP_proj {n m : ℕ} {x z : ℕ → ℝ} {C : Finset Ell} {p q : Name n m C → Fin 4 → ℝ} (hp : IsP n m x z C p) (hq : IsP n m x z C q) :
    PU6.IsProjIso p q (Equiv.refl _) := by
  obtain ⟨Θ, h⟩ := hp.bij
  obtain ⟨Θ', h'⟩ := hq.bij
  choose e he k hk using h
  choose e' he' k' hk' using h'
  have ee : ∀ i, e i = e' i := fun i => ev_inj fun y s => (he i y s).trans (he' i y s).symm
  refine ⟨Θ.symm.trans Θ', fun i => (k i)⁻¹ * k' i, fun i => ⟨mul_pos (inv_pos.2 (hk i).1) (hk' i).1, ?_⟩⟩
  have a : ((1 : ℝ), p i) = (k i)⁻¹ • Θ (e i) := by rw [(hk i).2, smul_smul, inv_mul_cancel₀ (hk i).1.ne', one_smul]
  rw [a, LinearEquiv.trans_apply, map_smul, LinearEquiv.symm_apply_apply, map_smul, ee, (hk' i).2, smul_smul]; rfl

/-! ## 2. The system without (A4) -/

section sys
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset Ell}

/-- the caps of C_1 as a family -/
abbrev fam (C₁ : Finset Ell) : {w // w ∈ C₁} → Ell := fun i => i.1

theorem box (hs : System N1 M1 Y C₁) {w : Ell} (hw : w ∈ C₁) {y : ℝ} {r : ℕ} (h : w.F y (row r) ≤ 0) : y < N1 ∧ r < M1 := by
  by_contra k
  have : (N1 : ℝ) ≤ y ∨ (M1 : ℝ) ≤ row r := by
    rcases not_and_or.1 k with k | k
    · exact Or.inl (not_lt.1 k)
    · exact Or.inr (by simp only [row]; exact_mod_cast not_lt.1 k)
  exact absurd (hs.A1 w hw _ _ this) (not_lt.2 h)

theorem sub_cols {y : ℝ} (h : y ∈ Cols N1 Y) : y ∈ Cols (N1 + 100) Y := by
  rcases h with h | ⟨k, hk, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, by omega, rfl⟩

theorem sys0 (hs : System N1 M1 Y C₁) : Sys0 N1 M1 Y (fam C₁) where
  hX := hs.hY
  ell := fun i => hs.caps i.1 i.2
  I1 := fun i => hs.A1 i.1 i.2
  I2hole := by
    intro i
    obtain ⟨t, ht, r, _, h⟩ := hs.A2hole i.1 i.2
    obtain ⟨b1, b2⟩ := box hs i.2 h.le
    exact ⟨_, PT4.Arith.cols_small hs.hY ht b1.le, r, b2.le, h⟩
  I2 := by
    intro i j hij x hx z hz h
    obtain ⟨t, ht, rfl⟩ := PT4.Arith.col_surj hs.hY (sub_cols hx)
    have hr : z < mm M1 := by simp only [mm]; omega
    have h1 := hs.A2disj i.1 i.2 j.1 j.2 (fun e => hij (Subtype.ext e)) t ht z hr
    have h2 := hs.A2rim j.1 j.2 i.1 i.2 t ht z hr
    rcases lt_trichotomy ((j.1).F (col N1 Y t) z) 0 with c | c | c
    · exact absurd ⟨h, c⟩ h1
    · exact absurd h (h2 c)
    · exact c
  I3 := by
    intro i e he
    refine hs.A3 i.1 i.2 e fun t ht r _ h => ?_
    obtain ⟨b1, b2⟩ := box hs i.2 h.le
    exact he _ (PT4.Arith.cols_small hs.hY ht b1.le) r b2.le h

/-! ## 3. The set C_0 and the names -/

open Classical in
/-- the caps C_0 -/
noncomputable def C0 (N1 M1 : ℕ) (Y : Finset ℝ) : Finset Ell :=
  haveI : Fintype {c : Ix0 // c.Ok N1 M1 Y.card} := Fintype.ofFinite _
  Finset.univ.image fun c : {c : Ix0 // c.Ok N1 M1 Y.card} => cap0 N1 M1 Y c.1

theorem mem_C0 {w : Ell} : w ∈ C0 N1 M1 Y ↔ ∃ c : {c : Ix0 // c.Ok N1 M1 Y.card}, cap0 N1 M1 Y c.1 = w := by
  classical
  simp only [C0, Finset.mem_image, Finset.mem_univ, true_and]

open Classical in
/-- the caps C = C_0 + C_1 -/
noncomputable def CC (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset Ell) : Finset Ell := C0 N1 M1 Y ∪ C₁

theorem mem_CC {w : Ell} : w ∈ CC N1 M1 Y C₁ ↔ ∃ κ : Kap {w // w ∈ C₁} N1 M1 Y, cap N1 M1 Y (fam C₁) κ = w := by
  classical
  rw [CC, Finset.mem_union, mem_C0]
  constructor
  · rintro (⟨c, h⟩ | h)
    · exact ⟨.inr c, h⟩
    · exact ⟨.inl ⟨w, h⟩, rfl⟩
  · rintro ⟨i | c, h⟩
    · exact Or.inr (by rw [← h]; exact i.2)
    · exact Or.inl ⟨c, h⟩

/-- the caps of C are named one to one -/
noncomputable def kapEquiv (hs : System N1 M1 Y C₁) : Kap {w // w ∈ C₁} N1 M1 Y ≃ {w : Ell // w ∈ CC N1 M1 Y C₁} :=
  Equiv.ofBijective (fun κ => ⟨cap N1 M1 Y (fam C₁) κ, mem_CC.2 ⟨κ, rfl⟩⟩)
    ⟨fun κ κ' h => (PT4.Cls.vec_ne (sys0 hs) (k := 1) (by rw [one_smul, show cap N1 M1 Y (fam C₁) κ = cap N1 M1 Y (fam C₁) κ' from congrArg Subtype.val h])).symm,
      fun w => by obtain ⟨κ, h⟩ := mem_CC.1 w.2; exact ⟨κ, Subtype.ext h⟩⟩

theorem kapEquiv_symm (hs : System N1 M1 Y C₁) (w : {w : Ell // w ∈ CC N1 M1 Y C₁}) : cap N1 M1 Y (fam C₁) ((kapEquiv hs).symm w) = w.1 :=
  congrArg Subtype.val ((kapEquiv hs).apply_symm_apply w)

/-- the printed names and the names of the construction -/
noncomputable def nu (hs : System N1 M1 Y C₁) : Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁) ≃ Vtx {w // w ∈ C₁} N1 M1 Y :=
  Equiv.sumCongr (Equiv.refl (Fin (nn N1 Y)) : Fin (nn N1 Y) ≃ ZMod (nn N1 Y))
    (Equiv.sumCongr (Equiv.refl (Fin (mm M1)) : Fin (mm M1) ≃ ZMod (mm M1)) (kapEquiv hs).symm)

export PT4.Arith (vt)
export PT4.Arith (vr)
theorem opn_iff {t r : ℕ} (ht : t < nn N1 Y) (hr : r < mm M1) :
    Opn (col N1 Y) row (CC N1 M1 Y C₁) t r ↔ ok N1 M1 Y (fam C₁) (t : ZMod (nn N1 Y)) (r : ZMod (mm M1)) := by
  constructor
  · intro h κ
    show 0 ≤ (cap N1 M1 Y (fam C₁) κ).F _ _
    rw [vt ht, vr hr]; exact h _ (mem_CC.2 ⟨κ, rfl⟩)
  · intro h w hw
    obtain ⟨κ, rfl⟩ := mem_CC.1 hw
    have := h κ
    simp only [PT4.Arith.val] at this
    rw [vt ht, vr hr] at this; exact this

theorem rim_iff {κ : Kap {w // w ∈ C₁} N1 M1 Y} {t r : ℕ} (ht : t < nn N1 Y) (hr : r < mm M1) :
    (cap N1 M1 Y (fam C₁) κ).F (col N1 Y t) (row r) = 0 ↔ rim N1 M1 Y (fam C₁) κ (t : ZMod (nn N1 Y)) (r : ZMod (mm M1)) := by
  simp only [PT4.Arith.rim, PT4.Arith.val]
  rw [vt ht, vr hr]; rfl

theorem TT_ev (t : ZMod (nn N1 Y)) (r : ZMod (mm M1)) (e : Fin 5 → ℝ) : TT N1 M1 Y t r e = ev e (col N1 Y t.val) (row r.val) := by
  simp only [PT4.Arith.TT, PT4.Red.T, pt, ev, row]; ring

/-- the vector of a name has the printed function -/
theorem ev_vec (hs : System N1 M1 Y C₁) (i : Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁)) (y s : ℝ) :
    ev (vec N1 M1 Y (fam C₁) (nu hs i)) y s = fun_ (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C₁) i y s := by
  have side : ∀ (n : ℕ) (f : ℕ → ℝ) (t : ℕ), t < n → ∀ y : ℝ, PT4.Arith.side n f t 0 + PT4.Arith.side n f t 1 * y + PT4.Arith.side n f t 2 * y ^ 2 = vfun n f t y := by
    intro n f t ht y
    by_cases h : t + 1 < n
    · simp only [PT4.Arith.side, vfun, h, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    · have e : n - 1 = t := by omega
      simp only [PT4.Arith.side, vfun, h, ite_false, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  rcases i with t | r | w
  · show ev (vec N1 M1 Y (fam C₁) (.inl (t : ZMod (nn N1 Y)))) y s = vfun _ _ _ _
    rw [← side _ _ _ t.isLt]
    have e : (ZMod.val (n := nn N1 Y) t) = (t : ℕ) := rfl
    simp only [ev, PT4.Arith.vec, e, Matrix.cons_val]; ring
  · show ev (vec N1 M1 Y (fam C₁) (.inr (.inl (r : ZMod (mm M1))))) y s = vfun _ _ _ _
    rw [← side _ _ _ r.isLt]
    have e : (ZMod.val (n := mm M1) r) = (r : ℕ) := rfl
    have e' : (fun k : ℕ => (k : ℝ)) = row := rfl
    simp only [ev, PT4.Arith.vec, e, e', Matrix.cons_val]; ring
  · show ev (cap N1 M1 Y (fam C₁) ((kapEquiv hs).symm w)).vec y s = w.1.F y s
    rw [kapEquiv_symm]
    simp only [ev, PT4.Arith.Ell.vec, PT4.Arith.Ell.F, Matrix.cons_val]; ring

/-! ## 4. The conditions (G1) to (G4) -/

/-- each hole has a cell of the grid -/
theorem hole_cell (hs : System N1 M1 Y C₁) (κ : Kap {w // w ∈ C₁} N1 M1 Y) : ∃ t < nn N1 Y, ∃ r < mm M1, (cap N1 M1 Y (fam C₁) κ).F (col N1 Y t) (row r) < 0 := by
  obtain ⟨t, r, ht, h⟩ := PT4.Cls.hole (sys0 hs) κ
  refine ⟨t, ht, r, ?_, h⟩
  have hg : PT4.Arith.Good N1 Y := hs.hY
  rcases κ with i | c
  · have := (box hs i.2 (r := r) h.le).2
    simp only [mm]; omega
  · have h1 := (PT4.Arith.c0_signs hg c.2 ht r).1 h
    have h0 : (t : ℤ) ≤ 0 → PT4.Arith.xi (col N1 Y t) ≤ 0 := by
      intro t0
      have t0 : t = 0 := by omega
      obtain ⟨u, hu, eu⟩ := PT4.Arith.col_surj hg (x := 0) (Or.inr ⟨0, by omega, by simp⟩)
      have le : col N1 Y t ≤ ((0 : ℤ) : ℝ) := by
        rcases Nat.eq_zero_or_pos u with a | a
        · rw [t0, ← a, eu]; simp
        · have := PT4.Arith.col_mono hg a hu
          rw [eu] at this; rw [t0]; push_cast; exact this.le
      simpa using (PT4.Arith.le_iff_xi _ 0).1 le
    have := (PT4.Cls.bord (PT4.Arith.cell hg ht) h0 h1 c.2).2.2.2
    simp only [mm]; omega

theorem g1 (hs : System N1 M1 Y C₁) : G1 (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C₁) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨κ, rfl⟩ := mem_CC.1 hw
    exact hole_cell hs κ
  · intro w hw w' hw' ne t ht r _ h
    obtain ⟨κ, rfl⟩ := mem_CC.1 hw
    obtain ⟨κ', rfl⟩ := mem_CC.1 hw'
    exact ne (by rw [PT4.Cls.disj (sys0 hs) κ κ' ht r h.1 h.2.le])
  · intro w hw t ht r hr h
    obtain ⟨κ, rfl⟩ := mem_CC.1 hw
    exact (opn_iff ht hr).2 ((layout0 (sys0 hs)).rim_ok κ _ _ ((rim_iff ht hr).1 h))

theorem three_sorted {n : ℕ} {P : ℕ → Prop} (h : ∀ a b : ℕ, ∃ t < n, P t ∧ t ≠ a ∧ t ≠ b) : ∃ t₁ t₂ t₃, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < n ∧ P t₁ ∧ P t₂ ∧ P t₃ := by
  obtain ⟨a, a1, a2, -, -⟩ := h 0 0
  obtain ⟨b, b1, b2, b3, -⟩ := h a a
  obtain ⟨c, c1, c2, c3, c4⟩ := h a b
  rcases lt_or_gt_of_ne b3 with h1 | h1 <;> rcases lt_or_gt_of_ne c3 with h2 | h2 <;> rcases lt_or_gt_of_ne c4 with h3 | h3
  · exact ⟨c, b, a, h3, h1, a1, c2, b2, a2⟩
  · exact ⟨b, c, a, h3, h2, a1, b2, c2, a2⟩
  · omega
  · exact ⟨b, a, c, h1, h2, c1, b2, a2, c2⟩
  · exact ⟨c, a, b, h2, h1, b1, c2, a2, b2⟩
  · omega
  · exact ⟨a, c, b, h2, h3, b1, a2, c2, b2⟩
  · exact ⟨a, b, c, h1, h3, c1, a2, b2, c2⟩

theorem g2 (hs : System N1 M1 Y C₁) : G2 (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C₁) := by
  have L := layout0 (sys0 hs)
  constructor
  · intro r hr
    refine three_sorted fun a b => ?_
    obtain ⟨t, o, h1, h2⟩ := L.row (r : ZMod (mm M1)) (a : ZMod (nn N1 Y)) (b : ZMod (nn N1 Y))
    have ht : t.val < nn N1 Y := ZMod.val_lt t
    have e : ((t.val : ℕ) : ZMod (nn N1 Y)) = t := ZMod.natCast_zmod_val t
    exact ⟨t.val, ht, (opn_iff ht hr).2 (by rw [e]; exact o), fun h => h1 (by rw [← h, e]), fun h => h2 (by rw [← h, e])⟩
  · intro t ht
    refine three_sorted fun a b => ?_
    obtain ⟨r, o, h1, h2⟩ := L.colu (t : ZMod (nn N1 Y)) (a : ZMod (mm M1)) (b : ZMod (mm M1))
    have hr : r.val < mm M1 := ZMod.val_lt r
    have e : ((r.val : ℕ) : ZMod (mm M1)) = r := ZMod.natCast_zmod_val r
    exact ⟨r.val, hr, (opn_iff ht hr).2 (by rw [e]; exact o), fun h => h1 (by rw [← h, e]), fun h => h2 (by rw [← h, e])⟩

theorem far_of {n a b : ℕ} (ha : a + 1 < n) (hb : b + 1 < n) (h : a ≠ b ∧ a + 1 ≠ b ∧ b + 1 ≠ a) : Far n a b := by
  refine ⟨h.1, ?_, ?_⟩
  · rw [Nat.mod_eq_of_lt ha]; exact h.2.1
  · rw [Nat.mod_eq_of_lt hb]; exact h.2.2

theorem g3 (hs : System N1 M1 Y C₁) : G3 (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C₁) := by
  have A := PT4.Cls.toSys (sys0 hs)
  constructor
  · intro z h1 h2
    have h2' : z ≤ M1 + 99 := by simp only [mm] at h2; omega
    have hP := PT4.Arith.PR_spec N1 M1 z
    refine ⟨fun k => PT4.Arith.PR N1 M1 z + 1 + 4 * (k : ℕ) + 2 * (z % 2) + Y.card, ?_, ?_, ?_⟩
    · intro k; have := k.isLt; simp only [nn]; omega
    · intro k l hkl
      have := k.isLt
      have := l.isLt
      have hne : (k : ℕ) ≠ l := fun e => hkl (Fin.ext e)
      exact far_of (by simp only [nn]; omega) (by simp only [nn]; omega) (by dsimp only; omega)
    · intro k
      have := k.isLt
      have D := PT4.Acn.dom_row A k (hd := ⟨h1, h2'⟩)
      obtain ⟨a, ha⟩ : ∃ a, a = PT4.Arith.PR N1 M1 z + 1 + 4 * (k : ℕ) + 2 * (z % 2) + Y.card := ⟨_, rfl⟩
      refine ⟨_, mem_CC.2 ⟨.inr ⟨.rdom z k, ⟨h1, h2'⟩⟩, rfl⟩, fun t s ht hr => ?_⟩
      rw [← ha] at D
      simp only [← ha] at ht
      obtain ⟨⟨o1, o2, o3, o4⟩, ⟨r1, r2, r3, r4⟩, -⟩ := D
      rw [PT4.Arith.pred_cast h1] at o1 o2 r1 r2
      rw [PT4.Arith.succ_cast] at o2 o3 o4 r2 r3 r4
      rw [PT4.Arith.succ_cast] at o4 r4
      have t1 : a < nn N1 Y := by simp only [nn]; omega
      have t2 : a + 1 < nn N1 Y := by simp only [nn]; omega
      have s1 : z - 1 < mm M1 := by simp only [mm]; omega
      have s2 : z + 1 < mm M1 := by simp only [mm]; omega
      rcases ht with rfl | rfl <;> rcases hr with rfl | rfl
      · exact ⟨(opn_iff t1 s1).2 o1, (rim_iff t1 s1).2 r1⟩
      · exact ⟨(opn_iff t1 s2).2 o3, (rim_iff t1 s2).2 r3⟩
      · exact ⟨(opn_iff t2 s1).2 o2, (rim_iff t2 s1).2 r2⟩
      · exact ⟨(opn_iff t2 s2).2 o4, (rim_iff t2 s2).2 r4⟩
  · intro t h1 h2
    have h2' : t ≤ N1 + Y.card + 99 := by simp only [nn] at h2; omega
    have hP := PT4.Arith.PC_spec (N1 + Y.card) M1 t
    refine ⟨fun k => PT4.Arith.PC (N1 + Y.card) M1 t + 1 + 4 * (k : ℕ) + 2 * (t % 2), ?_, ?_, ?_⟩
    · intro k; have := k.isLt; simp only [mm]; omega
    · intro k l hkl
      have := k.isLt
      have := l.isLt
      have hne : (k : ℕ) ≠ l := fun e => hkl (Fin.ext e)
      exact far_of (by simp only [mm]; omega) (by simp only [mm]; omega) (by dsimp only; omega)
    · intro k
      have := k.isLt
      have D := PT4.Acn.dom_col A k (hd := ⟨h1, h2'⟩)
      obtain ⟨a, ha⟩ : ∃ a, a = PT4.Arith.PC (N1 + Y.card) M1 t + 1 + 4 * (k : ℕ) + 2 * (t % 2) := ⟨_, rfl⟩
      refine ⟨_, mem_CC.2 ⟨.inr ⟨.cdom t k, ⟨h1, h2'⟩⟩, rfl⟩, fun s r hs' hr => ?_⟩
      rw [← ha] at D
      simp only [← ha] at hr
      obtain ⟨⟨o1, o2, o3, o4⟩, ⟨r1, r2, r3, r4⟩, -⟩ := D
      simp only [PT4.Arith.pred_cast h1, PT4.Arith.succ_cast] at o1 o2 o3 o4 r1 r2 r3 r4
      have t1 : a < mm M1 := by simp only [mm]; omega
      have t2 : a + 1 < mm M1 := by simp only [mm]; omega
      have s1 : t - 1 < nn N1 Y := by simp only [nn]; omega
      have s2 : t + 1 < nn N1 Y := by simp only [nn]; omega
      rcases hs' with rfl | rfl <;> rcases hr with rfl | rfl
      · exact ⟨(opn_iff s1 t1).2 o1, (rim_iff s1 t1).2 r1⟩
      · exact ⟨(opn_iff s1 t2).2 o2, (rim_iff s1 t2).2 r2⟩
      · exact ⟨(opn_iff s2 t1).2 o3, (rim_iff s2 t1).2 r3⟩
      · exact ⟨(opn_iff s2 t2).2 o4, (rim_iff s2 t2).2 r4⟩

theorem g4 (hs : System N1 M1 Y C₁) : G4 (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C₁) := by
  classical
  intro p q p1 p2 po q1 q2 qo
  have L := layout0 (sys0 hs)
  let J := Joined (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C₁)
  let Re : ℕ × ℕ → Prop := fun c => (c.1 < nn N1 Y ∧ c.2 < mm M1 ∧ Opn (col N1 Y) row (CC N1 M1 Y C₁) c.1 c.2) ∧ Relation.ReflTransGen J p c
  let a : ZMod (nn N1 Y) → SignType := fun t => if ∃ r, Re (t.val, r) then 1 else 0
  let b : ZMod (mm M1) → SignType := fun r => if ∃ t, Re (t, r.val) then 1 else 0
  have key : ∀ t r, ok N1 M1 Y (fam C₁) t r → a t = b r := by
    intro t r o
    have ht : t.val < nn N1 Y := ZMod.val_lt t
    have hr : r.val < mm M1 := ZMod.val_lt r
    have oo : Opn (col N1 Y) row (CC N1 M1 Y C₁) t.val r.val :=
      (opn_iff ht hr).2 (by rw [ZMod.natCast_zmod_val t, ZMod.natCast_zmod_val r]; exact o)
    have e : (∃ r', Re (t.val, r')) ↔ ∃ t', Re (t', r.val) := by
      constructor
      · rintro ⟨r', h1, h2⟩
        exact ⟨t.val, ⟨ht, hr, oo⟩, h2.tail ⟨h1, ⟨ht, hr, oo⟩, Or.inl rfl⟩⟩
      · rintro ⟨t', h1, h2⟩
        exact ⟨r.val, ⟨ht, hr, oo⟩, h2.tail ⟨h1, ⟨ht, hr, oo⟩, Or.inr rfl⟩⟩
    simp only [a, b, e]
  obtain ⟨s, h1, -⟩ := L.conn a b key
  have hp : a (p.1 : ZMod (nn N1 Y)) = 1 := by
    have : ∃ r, Re (((p.1 : ZMod (nn N1 Y))).val, r) := ⟨p.2, by rw [vt p1]; exact ⟨⟨p1, p2, po⟩, Relation.ReflTransGen.refl⟩⟩
    simp only [a, this, ite_true]
  have hq : a (q.1 : ZMod (nn N1 Y)) = 1 := by rw [h1, ← h1 (p.1 : ZMod (nn N1 Y)), hp]
  have : ∃ r, Re (((q.1 : ZMod (nn N1 Y))).val, r) := by
    by_contra h
    simp only [a, h, ite_false] at hq
    exact absurd hq (by decide)
  obtain ⟨r, h2, h3⟩ := this
  rw [vt q1] at h2 h3
  exact h3.tail ⟨h2, ⟨q1, q2, qo⟩, Or.inl rfl⟩

theorem rigid0 (hs : System N1 M1 Y C₁) : ∀ w ∈ C0 N1 M1 Y, IsCap w ∧ Rigid (nn N1 Y) (mm M1) (col N1 Y) row w := by
  intro w hw
  obtain ⟨c, rfl⟩ := mem_C0.1 hw
  have p : 0 < (cap0 N1 M1 Y c.1).la ∧ 0 < (cap0 N1 M1 Y c.1).mu := PT4.Cls.cap_pos (sys0 hs) (.inr c)
  obtain ⟨t, _, r, _, h⟩ := hole_cell hs (.inr c)
  have h : (cap0 N1 M1 Y c.1).F (col N1 Y t) (row r) < 0 := h
  refine ⟨⟨p.1, p.2, ?_⟩, fun e he => ?_⟩
  · have a1 := mul_nonneg p.1.le (sq_nonneg (col N1 Y t - (cap0 N1 M1 Y c.1).c))
    have a2 := mul_nonneg p.2.le (sq_nonneg (row r - (cap0 N1 M1 Y c.1).d))
    simp only [PT4.Arith.Ell.F] at h; linarith
  · obtain ⟨k, hk⟩ := (layout0 (sys0 hs)).ker (.inr c) e (fun t r h => by
      rw [TT_ev]
      exact he _ (ZMod.val_lt t) _ (ZMod.val_lt r) h)
    refine ⟨k, fun y s => ?_⟩
    rw [hk]
    show ev (k • (cap0 N1 M1 Y c.1).vec) y s = _
    simp only [ev, PT4.Arith.Ell.vec, PT4.Arith.Ell.F, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]; ring

/-! ## 5. The polytope P(C) -/

/-- the two functions v that are 0 in the column t have different second zeros -/
theorem two_v {n : ℕ} {x : ℕ → ℝ} (hn : 4 ≤ n) (hx : ∀ a b, a < b → b < n → x a < x b) {t : ℕ} (ht : t < n) :
    ∃ i j : Fin n, ∃ q q' a a' : ℝ, q ≠ q' ∧ a ≠ 0 ∧ a' ≠ 0 ∧ (∀ y, vfun n x i y = a * ((y - x t) * (y - q))) ∧ ∀ y, vfun n x j y = a' * ((y - x t) * (y - q')) := by
  have key1 : ∃ i : Fin n, ∃ q a : ℝ, a ≠ 0 ∧ (∀ y, vfun n x i y = a * ((y - x t) * (y - q))) ∧ q = x ((t + 1) % n) := by
    by_cases h : t + 1 < n
    · exact ⟨⟨t, ht⟩, x (t + 1), 1, one_ne_zero, fun y => by simp only [vfun, h, ite_true, one_mul], by rw [Nat.mod_eq_of_lt h]⟩
    · have e : n - 1 = t := by omega
      have e' : t + 1 = n := by omega
      exact ⟨⟨t, ht⟩, x 0, -1, by norm_num, fun y => by simp only [vfun, h, ite_false, e]; ring, by rw [e', Nat.mod_self]⟩
  have key2 : ∃ i : Fin n, ∃ q a : ℝ, a ≠ 0 ∧ (∀ y, vfun n x i y = a * ((y - x t) * (y - q))) ∧ q = x (if t = 0 then n - 1 else t - 1) := by
    by_cases h : t = 0
    · subst h
      have e : ¬ (n - 1 + 1 < n) := by omega
      exact ⟨⟨n - 1, by omega⟩, x (n - 1), -1, by norm_num, fun y => by simp only [vfun, e, ite_false]; ring, by simp⟩
    · have e : t - 1 + 1 = t := by omega
      exact ⟨⟨t - 1, by omega⟩, x (t - 1), 1, one_ne_zero, fun y => by simp only [vfun, e, ht, ite_true]; ring, by simp [h]⟩
  obtain ⟨i, q, a, a0, h1, e1⟩ := key1
  obtain ⟨j, q', a', a0', h2, e2⟩ := key2
  refine ⟨i, j, q, q', a, a', ?_, a0, a0', h1, h2⟩
  have inj : ∀ {u v : ℕ}, u < n → v < n → u ≠ v → x u ≠ x v := by
    intro u v hu hv h
    rcases lt_or_gt_of_ne h with h | h
    · exact (hx u v h hv).ne
    · exact (hx v u h hu).ne'
  rw [e1, e2]
  by_cases h : t + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    split_ifs with h0
    · exact inj h (by omega) (by omega)
    · exact inj h (by omega) (by omega)
  · have e' : t + 1 = n := by omega
    rw [e', Nat.mod_self, if_neg (by omega)]
    exact inj (by omega) (by omega) (by omega)

/-- some v is not 0 in the column t -/
theorem v_off {n : ℕ} {x : ℕ → ℝ} (hn : 4 ≤ n) (hx : ∀ a b, a < b → b < n → x a < x b) {t : ℕ} (ht : t < n) : ∃ i : Fin n, vfun n x i (x t) ≠ 0 := by
  by_cases h : 2 ≤ t
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp only [vfun, show 0 + 1 < n by omega, ite_true]
    exact mul_ne_zero (sub_ne_zero.2 (hx 0 t (by omega) ht).ne') (sub_ne_zero.2 (hx (0 + 1) t (by omega) ht).ne')
  · refine ⟨⟨2, by omega⟩, ?_⟩
    simp only [vfun, show 2 + 1 < n by omega, ite_true]
    exact mul_ne_zero (sub_ne_zero.2 (hx t 2 (by omega) (by omega)).ne) (sub_ne_zero.2 (hx t (2 + 1) (by omega) (by omega)).ne)

/-- a linear form that is 0 at the two functions v that are 0 in the column t: its coefficients -/
theorem coeffs {X q q' a a' c0 c1 c2 : ℝ} (hq : q ≠ q') (ha : a ≠ 0) (ha' : a' ≠ 0) (h : a * (X * q * c0 - (X + q) * c1 + c2) = 0)
    (h' : a' * (X * q' * c0 - (X + q') * c1 + c2) = 0) : c1 = X * c0 ∧ c2 = X ^ 2 * c0 := by
  have h := (mul_eq_zero.1 h).resolve_left ha
  have h' := (mul_eq_zero.1 h').resolve_left ha'
  have e : c1 = X * c0 := mul_left_cancel₀ (sub_ne_zero.2 hq) (by linear_combination h' - h)
  exact ⟨e, by rw [e] at h; linear_combination h⟩

/-- a face of P(C) that contains the vertices of the cell (t,r) is the face of the cell or the whole polytope -/
theorem cell_max {n m : ℕ} {x z : ℕ → ℝ} {C : Finset Ell} (hn : 4 ≤ n) (hm : 4 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b)
    {p : Name n m C → Fin 4 → ℝ}
    (hb : ∃ Θ : (Fin 5 → ℝ) ≃ₗ[ℝ] (ℝ × (Fin 4 → ℝ)), ∀ i, ∃ e : Fin 5 → ℝ, (∀ y s, ev e y s = fun_ n m x z C i y s) ∧ ∃ k : ℝ, 0 < k ∧ Θ e = k • ((1 : ℝ), p i))
    {t r : ℕ} (ht : t < n) (hr : r < m) {Z' : Set (Name n m C)} (hZ : PU6.IsFace p Z') (sub : {i | fun_ n m x z C i (x t) (z r) = 0} ⊆ Z') :
    Z' = {i | fun_ n m x z C i (x t) (z r) = 0} ∨ Z' = Set.univ := by
  obtain ⟨Θ, h⟩ := hb
  choose e he k hk using h
  obtain ⟨φ, -, rfl⟩ := (face_form Z').1 hZ
  let χ : Dual ℝ (Fin 5 → ℝ) := φ ∘ₗ Θ.toLinearMap
  have hχ : ∀ i, χ (e i) = k i * φ (1, p i) := by
    intro i; show φ (Θ (e i)) = _
    rw [(hk i).2, map_smul, smul_eq_mul]
  have zero : ∀ i, fun_ n m x z C i (x t) (z r) = 0 → χ (e i) = 0 := by
    intro i hi
    have : φ (1, p i) = 0 := sub hi
    rw [hχ, this, mul_zero]
  have D := PT4.Arith.dual5 χ
  obtain ⟨c0, h0⟩ : ∃ c, c = χ (Pi.single 0 1) := ⟨_, rfl⟩
  obtain ⟨c1, h1⟩ : ∃ c, c = χ (Pi.single 1 1) := ⟨_, rfl⟩
  obtain ⟨c2, h2⟩ : ∃ c, c = χ (Pi.single 2 1) := ⟨_, rfl⟩
  obtain ⟨c3, h3⟩ : ∃ c, c = χ (Pi.single 3 1) := ⟨_, rfl⟩
  obtain ⟨c4, h4⟩ : ∃ c, c = χ (Pi.single 4 1) := ⟨_, rfl⟩
  simp only [← h0, ← h1, ← h2, ← h3, ← h4] at D
  have col : ∀ (i : Fin n) (q a : ℝ), (∀ y, vfun n x i y = a * ((y - x t) * (y - q))) → a * (x t * q * c0 - (x t + q) * c1 + c2) = 0 := by
    intro i q a h
    have e1 : e (.inl i) = ![a * (x t * q), a * -(x t + q), a, 0, 0] := ev_inj fun y s => by
      rw [he]; show vfun n x i y = _
      rw [h]; simp only [ev, Matrix.cons_val]; ring
    have := zero (.inl i) (by show vfun n x i (x t) = 0; rw [h]; ring)
    rw [D, e1] at this
    simp only [Matrix.cons_val] at this
    linear_combination this
  have rw_ : ∀ (i : Fin m) (q a : ℝ), (∀ y, vfun m z i y = a * ((y - z r) * (y - q))) → a * (z r * q * c0 - (z r + q) * c3 + c4) = 0 := by
    intro i q a h
    have e1 : e (.inr (.inl i)) = ![a * (z r * q), 0, 0, a * -(z r + q), a] := ev_inj fun y s => by
      rw [he]; show vfun m z i s = _
      rw [h]; simp only [ev, Matrix.cons_val]; ring
    have := zero (.inr (.inl i)) (by show vfun m z i (z r) = 0; rw [h]; ring)
    rw [D, e1] at this
    simp only [Matrix.cons_val] at this
    linear_combination this
  obtain ⟨i, j, q, q', a, a', n1, n2, n3, a1, a2⟩ := two_v hn hx ht
  obtain ⟨u1, u2⟩ := coeffs n1 n2 n3 (col i q a a1) (col j q' a' a2)
  obtain ⟨i, j, q, q', a, a', n1, n2, n3, a1, a2⟩ := two_v hm hz hr
  obtain ⟨u3, u4⟩ := coeffs n1 n2 n3 (rw_ i q a a1) (rw_ j q' a' a2)
  have V : ∀ i, k i * φ (1, p i) = c0 * fun_ n m x z C i (x t) (z r) := by
    intro i
    rw [← hχ, D, u1, u2, u3, u4, ← he i]; simp only [ev]; ring
  by_cases c : c0 = 0
  · right
    ext i
    have := V i
    rw [c, zero_mul] at this
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (mul_eq_zero.1 this).resolve_left (hk i).1.ne'
  · left
    ext i
    have := V i
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h; rw [h, mul_zero] at this; exact (mul_eq_zero.1 this.symm).resolve_left c
    · intro h; rw [h, mul_zero] at this; exact (mul_eq_zero.1 this).resolve_left (hk i).1.ne'

/-- `pol` with the printed names -/
noncomputable def pp (hs : System N1 M1 Y C₁) (i : Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁)) : Fin 4 → ℝ := pol N1 M1 Y (fam C₁) (nu hs i)

theorem pp_proj (hs : System N1 M1 Y C₁) : PU6.IsProjIso (pol N1 M1 Y (fam C₁)) (pp hs) (nu hs).symm :=
  ⟨LinearEquiv.refl _ _, fun _ => 1, fun i => ⟨one_pos, by simp [pp]⟩⟩

theorem isP (hs : System N1 M1 Y C₁) : IsP (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C₁) (pp hs) := by
  have E := exist (sys0 hs)
  have hb : ∃ Θ : (Fin 5 → ℝ) ≃ₗ[ℝ] (ℝ × (Fin 4 → ℝ)), ∀ i, ∃ e : Fin 5 → ℝ, (∀ y s, ev e y s = fun_ (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C₁) i y s) ∧
      ∃ k : ℝ, 0 < k ∧ Θ e = k • ((1 : ℝ), pp hs i) := by
    refine ⟨(PT4.Cls.tht (sys0 hs)).symm, fun i => ⟨vec N1 M1 Y (fam C₁) (nu hs i), ev_vec hs i, _, PT4.Cls.vec_pos (sys0 hs) (nu hs i), ?_⟩⟩
    rw [LinearEquiv.symm_apply_eq, map_smul]
    exact PT4.Cls.tht_pol (sys0 hs) (nu hs i)
  have hn : 4 ≤ nn N1 Y := by simp only [nn]; omega
  have hm : 4 ≤ mm M1 := by simp only [mm]; omega
  have hx : ∀ a b, a < b → b < nn N1 Y → col N1 Y a < col N1 Y b := fun a b h h' => PT4.Arith.col_mono hs.hY h h'
  have hz : ∀ a b, a < b → b < mm M1 → row a < row b := fun a b h _ => by simp only [row]; exact_mod_cast h
  refine ⟨⟨?_, E.poly.2.comp_embedding (nu hs).toEmbedding⟩, hb, ?_⟩
  · have : Set.range (pp hs) = Set.range (pol N1 M1 Y (fam C₁)) := (nu hs).surjective.range_comp _
    rw [this]; exact E.poly.1
  · intro t ht r hr o
    refine ⟨?_, ?_, fun Z' hZ' sub => cell_max hn hm hx hz hb ht hr hZ' sub⟩
    · have o' := (opn_iff ht hr).1 o
      have F := (proj_comb (pp_proj hs) _).1 (E.face _ _ o')
      convert F using 1
      ext i
      have a := (PT4.Cls.form_val (sys0 hs) o' (nu hs i)).2
      rw [TT_ev, vt ht, vr hr, ev_vec] at a
      simp only [Set.mem_ofPred_eq, a, Set.mem_image]
      constructor
      · intro h; exact ⟨_, h, by simp⟩
      · rintro ⟨j, h, rfl⟩; simpa using h
    · obtain ⟨i, hi⟩ := v_off hn hx ht
      intro h
      have : (Sum.inl i : Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁)) ∈ {i | fun_ (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C₁) i (col N1 Y t) (row r) = 0} := by rw [h]; trivial
      exact hi this

/-! ## 6. Projective uniqueness from the printed (A4) -/

theorem pol_unique (hs : System N1 M1 Y C₁) : PU6.ProjectivelyUnique (pol N1 M1 Y (fam C₁)) := by
  intro κ _ w _ σ hσ
  have L := layout0 (sys0 hs)
  have E := exist (sys0 hs)
  have hg : PT4.Arith.Good N1 Y := hs.hY
  obtain ⟨F, a₀, Ψ, hR, hF, hΨ⟩ := PT4.Cls.first L E (fun k x hx e => (hs.hY x hx).2.2 k (by exact_mod_cast e)) (fun a => ∀ t, a t = pt (col N1 Y t.val))
    (fun a pa ints caps => by
      let α : ℝ → ℝ × ℝ := fun y => a ((PT4.Arith.puCidx N1 Y y : ℕ) : ZMod (nn N1 Y))
      have back : ∀ t < nn N1 Y, α (col N1 Y t) = a (t : ZMod (nn N1 Y)) := by
        intro t ht
        obtain ⟨h1, h2⟩ := PT4.Arith.puCidxSpec L (PT4.Arith.col_mem hg ht)
        show a _ = a _
        rw [PT4.Arith.puColInj L h1 ht h2]
      have aint : ∀ k : ℕ, k ≤ N1 + 100 → α k = ((k : ℝ), (k : ℝ) ^ 2) := by
        intro k hk
        obtain ⟨t, ht, e⟩ := PT4.Arith.col_surj hg (x := (k : ℝ)) (Or.inr ⟨k, hk, rfl⟩)
        rw [← e, back t ht, ints _ k (by rw [vt ht, e]), e]; rfl
      have H := hs.A4 α (by
          intro t ht
          obtain ⟨u, v, w, H⟩ := polygon_of_Poly pa t ht
          refine ⟨u, v, w, fun s hs' => ?_⟩
          have := H s hs'
          simp only [back s hs']
          exact this) aint
        (by
          intro w hw
          obtain ⟨f, g, h⟩ := caps ⟨w, hw⟩
          have val : ∀ t < nn N1 Y, ∀ r < mm M1, PT4.Arith.aff f (α (col N1 Y t)) + (g 0 + g 1 * row r + g 2 * row r ^ 2) =
              PT4.Arith.aff f (a (t : ZMod (nn N1 Y))) + PT4.Arith.aff g (pt (((r : ZMod (mm M1))).val : ℝ)) := by
            intro t ht r hr
            rw [back t ht, vr hr]; rfl
          refine ⟨f, g, fun t ht r hr h0 => ?_, ?_⟩
          · have rm : rim N1 M1 Y (fam C₁) (.inl ⟨w, hw⟩) (t : ZMod (nn N1 Y)) (r : ZMod (mm M1)) := (rim_iff (κ := .inl ⟨w, hw⟩) ht hr).1 h0
            rw [val t ht r hr]
            exact (h _ _ (L.rim_ok _ _ _ rm)).2.2 rm
          · obtain ⟨t, r, o, nr⟩ := L.off (.inl ⟨w, hw⟩)
            refine ⟨t.val, ZMod.val_lt t, r.val, ZMod.val_lt r, ?_⟩
            rw [val _ (ZMod.val_lt t) _ (ZMod.val_lt r), ZMod.natCast_zmod_val t, ZMod.natCast_zmod_val r]
            exact fun e => nr ((h t r o).2.1 e))
      intro t
      have ht : t.val < nn N1 Y := ZMod.val_lt t
      have e : ((t.val : ℕ) : ZMod (nn N1 Y)) = t := ZMod.natCast_zmod_val t
      rcases PT4.Arith.col_mem hg ht with h | ⟨k, _, h⟩
      · have := H _ h
        rw [back _ ht, e] at this
        exact this
      · rw [ints t k h, h]) w σ hσ
  refine PT4.Cls.finish L E w σ F Ψ hF fun t r o => ?_
  rw [← hR t]; exact hΨ t r o

/-- THEOREM 10.2 for arithmetic systems with the printed condition (A4) -/
theorem completion_printed (hs : System N1 M1 Y C₁) :
    ∃ C₀ C : Finset Ell, (∀ w, w ∈ C ↔ w ∈ C₀ ∨ w ∈ C₁) ∧ (∀ w ∈ C₀, IsCap w ∧ Rigid (nn N1 Y) (mm M1) (col N1 Y) row w) ∧
      G1 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G2 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G3 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G4 (nn N1 Y) (mm M1) (col N1 Y) row C ∧
      (∃ p, IsP (nn N1 Y) (mm M1) (col N1 Y) row C p) ∧
      ∀ p, IsP (nn N1 Y) (mm M1) (col N1 Y) row C p → PU6.ProjectivelyUnique p ∧
        ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), PU6.IsPolytope w ∧ PU6.CombEquiv p w ∧ ∀ i j, w i j ∈ L) ↔ ∀ y ∈ Y, y ∈ L := by
  classical
  refine ⟨C0 N1 M1 Y, CC N1 M1 Y C₁, fun w => by rw [CC, Finset.mem_union], rigid0 hs, g1 hs, g2 hs, g3 hs, g4 hs, ⟨_, isP hs⟩, fun p hp => ?_⟩
  have Q : PU6.IsProjIso (pol N1 M1 Y (fam C₁)) p ((nu hs).symm.trans (Equiv.refl _)) := proj_trans (pp_proj hs) (isP_proj (isP hs) hp)
  have U := pu_transfer Q (pol_unique hs)
  refine ⟨U, fun L => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨κ, _, w, h1, ⟨τ, h2⟩, h3⟩
    exact PT4.Eng.down0 (sys0 hs) (proj_trans Q (U κ w h1 τ h2)) L h3
  · have E := exist (sys0 hs)
    exact ⟨Vtx {w // w ∈ C₁} N1 M1 Y, Fintype.ofFinite _, pol N1 M1 Y (fam C₁), E.poly, ⟨_, proj_comb (proj_symm Q)⟩, E.coord L h⟩

end sys

end PT4.PapLay

#print axioms PT4.PapLay.completion_printed
